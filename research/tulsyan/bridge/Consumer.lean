import Grid
open CountingRoom.Tulsyan
example {A K I J : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Field K]
    [Fintype I] [Fintype J] (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = CountingRoom.Tulsyan.matching Full A K)
    (large : 485200000 ≤ Fintype.card A) : Fintype.card A ^ 9 ≤ total R + total C :=
  Bridge.nine R C h large
#print axioms CountingRoom.Tulsyan.Bridge.nine
