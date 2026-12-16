{ pkgs }:
let
  config = pkgs.writeText "counting-room-pilot.json" (builtins.toJSON {
    state = "counting-room/pilot-20261215";
    start = "2026-12-15T22:57:22-08:00";
    cutoff = "2026-12-22T22:57:00-08:00";
    review = "57 * * * *";
    programs = {
      inference = {
        cron = "9,39 * * * *";
        workers = 4;
        aim = "Investigate smaller representations, different shapes and cheaper evaluation of existing trained transformers. Start from Counting Room's own tensor geometry discoveries. Test the whole learned function and quantify fidelity. Leave deployment tuning aside.";
      };
      sat = {
        cron = "0,15,30,45 * * * *";
        workers = 6;
        aim = "P = NP. Seek constructive shortcuts for SAT. Account for discovery, representation, arithmetic and witness recovery against the best competing schedule.";
      };
      tensor = {
        cron = "13,28,43,58 * * * *";
        workers = 5;
        aim = "P ≠ NP. Seek lower bounds that survive shared computation. Identify exactly what prevents a restricted result from reaching general circuits.";
      };
      tulsyan = {
        cron = "29,59 * * * *";
        workers = 6;
        aim = "General mathematical discovery. Follow fertile questions beyond Tulsyan’s grid, including bridges between tensor geometry and the geometry of integers. Preserve outstanding proof and review work.";
      };
    };
    approach = ''
      Use Alpöge, Anthropic and OpenAI's tensor and integer geometry as a starting point.
      Try a genuinely different mathematical approach when useful. Name a concrete
      prediction or counterexample that could distinguish it. Follow promising detours.
    '';
  });
in pkgs.writeShellApplication {
  name = "pilot";
  runtimeInputs = [ pkgs.python3 pkgs.git ];
  text = ''
    export PILOT_CONFIG=${config}
    exec python3 -B ${./.}/pilot.py "$@"
  '';
}
