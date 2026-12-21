import CutClass
namespace BB.Cut
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid total)
open Compressed66 (score count countRep)
def commands (tm : TM) := total ((List.range 5).map fun p =>
  total ((List.range 7).map fun x => if ((tm p x).bind Action.next).isSome then 1 else 0))
end BB.Cut
