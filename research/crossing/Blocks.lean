import P.M32970

/-! Equations (27), (30), (31) with the index order of M32970. -/
namespace CountingRoom.Crossing

abbrev Block := Fin 8

def sigma (p q : Block) : Int :=
  let a := p.val / 4
  let b := p.val / 2 % 2
  let c := p.val % 2
  let d := q.val / 4
  let e := q.val / 2 % 2
  let f := q.val % 2
  if (a*d + a*e + a*f + b*e + b*f + c*f + d*b*c + a*e*c + a*b*f) % 2 = 0
  then 1 else -1

def row (x y u v : Block) : Int :=
  if x.val ^^^ y.val = v.val ^^^ u.val then sigma x y * sigma v u else 0

set_option maxHeartbeats 8000000 in
theorem eight : ∀ x y u v : Block,
    row x y u v + row x u y v = 2 * w357961.w747749 3 ![x,y,v,u] := by
  decide +kernel

#print axioms eight
end CountingRoom.Crossing
