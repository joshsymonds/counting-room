{
  description = "Counting Room — reading the December Arithmetic proofs";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/d4f25a3e562008648d45bcf2d70bcc7422cad84e";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      # Keep the official build's Git hash and bundled libraries for Mathlib.
      lean = pkgs.stdenv.mkDerivation rec {
        pname = "lean";
        version = "4.34.1";
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
          hash = "sha256-R79LvXj3DC6WcFmKtxJNkrbvtzMP8z5fu0Aw9v1y5OQ=";
        };
        nativeBuildInputs = [ pkgs.zstd pkgs.patchelf ];
        dontConfigure = true;
        dontBuild = true;
        dontFixup = true;
        installPhase = ''
          mkdir -p $out
          mv * $out/
          for exe in $out/bin/*; do
            if patchelf --print-interpreter "$exe" >/dev/null 2>&1; then
              patchelf --set-interpreter "$(cat $NIX_CC/nix-support/dynamic-linker)" "$exe"
            fi
          done
        '';
      };
      pilot = import ./pilot { inherit pkgs; };
      tools = [ lean ] ++ (with pkgs; [ python3 git curl ripgrep jq gnutar gzip ]);
      checkBridge = pkgs.writeShellApplication {
        name = "check-bridge";
        runtimeInputs = tools ++ [ pkgs.coreutils pkgs.util-linux ];
        text = ''
          check=research/tulsyan/bridge/check
          root=$(git rev-parse --show-toplevel)
          # While the bridge is under development it may live in a separate worktree.
          if [[ ! -x "$root/$check" ]]; then
            matches=()
            while IFS= read -r -d "" field; do
              if [[ $field == "worktree "* && -x "''${field#worktree }/$check" ]]; then
                matches+=("''${field#worktree }")
              fi
            done < <(git worktree list --porcelain -z)
            if (( ''${#matches[@]} != 1 )); then
              echo "Expected $check here or in exactly one linked worktree. Run from the bridge checkout." >&2
              exit 1
            fi
            root="''${matches[0]}"
            echo "Using bridge worktree $root" >&2
          fi

          oai="$root/.reference/openai/math"
          mathlib="$root/.reference/alpoge/Arithmetic/project-11/.lake/packages/mathlib"
          if [[ ! -d "$oai/lean" || ! -d "$mathlib" ]]; then
            echo "Missing references under $root. Run ./fetch in the dev shell and check out openai/math as described in README.md." >&2
            exit 1
          fi
          # Keep the cache name compatible with the first full build.
          oaiRev=$(git -C "$oai" rev-parse HEAD)
          mathlibRev=$(git -C "$mathlib" rev-parse HEAD)
          key="bridge-${lean.version}-''${oaiRev:0:8}-''${mathlibRev:0:8}"
          cache="''${XDG_CACHE_HOME:-$HOME/.cache}/counting-room"
          export BRIDGE_BUILD="''${BRIDGE_BUILD:-$cache/$key}"
          umask 077
          mkdir -p "$BRIDGE_BUILD"
          # The checker changes directories and also writes local modules here.
          BRIDGE_BUILD=$(realpath "$BRIDGE_BUILD")
          exec flock "$BRIDGE_BUILD/.check.lock" "$root/$check" "$@"
        '';
      };
    in {
      packages.${system} = {
        default = lean;
        check-bridge = checkBridge;
        inherit pilot;
      };
      devShells.${system}.default = pkgs.mkShell {
        packages = tools ++ [ checkBridge pilot ];
        # Link new executables (including the Mathlib cache tool) with the NixOS loader.
        LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
        LEAN_NUM_THREADS = "6";
      };
    };
}
