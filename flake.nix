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
    in {
      packages.${system}.default = lean;
      devShells.${system}.default = pkgs.mkShell {
        packages = [ lean ] ++ (with pkgs; [ python3 git curl ripgrep jq gnutar gzip ]);
        # Link new executables (including the Mathlib cache tool) with the NixOS loader.
        LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
        LEAN_NUM_THREADS = "6";
      };
    };
}
