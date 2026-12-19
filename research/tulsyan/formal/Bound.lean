import Equality
noncomputable section
namespace BinaryGrid
open Matrix CountingRoom.Tulsyan
variable {K R S : Type} [Field K] [Fintype R] [Fintype S]
variable {X : Family K Block R} {W : Family K S Block}
  {e b c z l g e' b' c' z' l' g' : ℤ}

/-- The test with only one nonzero slice can use thirteen additional partners. -/
theorem longTest (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (p' : Regular (fun i => (W i)ᵀ) e' b' c') (q' : Regular (fun i => (X i)ᵀ) z' l' g')
    (hm : 68 ≤ z'-e') (hd : b-c = 0) : z-e + 13*l ≤ 144 := by
  let D : Label → Small K := fun i => if i = 15 then 1 else 0
  obtain ⟨Y,Z,hr⟩ := h D
  have zero (i : Label) (hi : i.val < 15) : D i = 0 :=
    ite_eq_right (by rintro rfl; exact (by decide : ¬ (15:Label).val < 15) hi)
  have a := (refinedTable (refineProfile h.flip p' q' hr.flip
    (fun i hi => by simp [zero i (by omega)]))).1
  unfold Possible at a
  let s : Finset Label := ((Finset.univ.erase 0).erase 1).erase 15
  have hv (i : Label) (hi : i ∈ s) : i.val < 15 :=
    (by decide : ∀ j ∈ s, j.val < 15) i hi
  have v := starOn h p q hr zero (s:=s) (by decide) (by decide) hv
    (by decide) 13 (by decide)
  rw [hd] at v
  norm_num [loss] at v
  have := (hr.room rfl).2.1
  omega

set_option maxHeartbeats 800000 in
/-- Order the scores before choosing the probe so the untransposed side carries
the larger score. The two probes can have different coefficient kernels. -/
theorem orderedScores (h : FreeSlices X W) (p : Regular X e b c) (q : Regular W z l g)
    (p' : Regular (fun i => (W i)ᵀ) e' b' c') (q' : Regular (fun i => (X i)ᵀ) z' l' g')
    (ord : z'-e' ≤ z-e) : z-e+(z'-e') ≤ 139 := by
  obtain ⟨Y,Z,hr⟩ := h probe
  have a := refineProfile h p q hr probe_zero
  have a' := refineProfile h.flip p' q' hr.flip (fun i hi => by simp [probe_zero i hi])
  obtain ⟨pos,border⟩ := refinedTable a
  have pos' := (refinedTable a').1
  unfold Possible at pos pos'
  have room := (hr.room rfl).2.1
  by_contra neg
  have hm : 68 ≤ z'-e' := by omega
  have top : z-e = 72 → l = 0 ∧ e = 40 ∧ b-c = 0 := by
    intro big
    obtain ⟨hd,other⟩ := border.2 big (by omega)
    have long := longTest h p q p' q' hm hd
    have tr := tripleTest h p q hr probe_zero
    rw [hd] at tr
    rcases other with large|⟨zero,he|he⟩
    · omega
    · rw [he] at tr
      omega
    · exact ⟨zero,he,hd⟩
  have ker := a.toProfile.ker
  have full : dim Y.mulVecLin.ker + dim Zᵀ.mulVecLin.ker = 256 := by
    by_cases big : z-e = 72
    · obtain ⟨hl,he,hd⟩ := top big
      omega
    · omega
  have eq := (hr.room rfl).2.2 full
  have stable (i : Label) : ∀ v ∈ Y.mulVecLin.ker, act (probe i) v ∈ Y.mulVecLin.ker :=
    fun v hv => by rw [eq]; exact hr.incl i v hv
  obtain ⟨k,hk⟩ := stableDim _ (stable 14) (stable 13)
  have shape : (z-e = 72 ∧ l = 0 ∧ e = 40 ∧ b-c = 0) ∨
      (z-e = 70 ∧ e = 46 ∧ b-c = 4 ∧ l = 16) := by
    by_cases big : z-e = 72
    · exact Or.inl ⟨big,top big⟩
    · right
      have mid : z-e = 70 := by omega
      exact ⟨mid,border.1 mid (by omega)⟩
  have sat : 4*z = 256+l+16*((2*e-3*(b-c))/16)+16*((3*e-5*(b-c))/16) := by
    rcases shape with ⟨_,_,he,hd⟩|⟨_,he,hd,_⟩ <;> rw [he,hd] <;> omega
  obtain ⟨n,low,high⟩ := rigidity h p q hr full sat
  rcases shape with ⟨_,_,he,hd⟩|⟨_,he,hd,_⟩ <;> rw [he,hd] at low <;> omega

theorem slices373 (h : FreeSlices X W) (hx : Uniform X) (hw : Uniform W)
    (hx' : Uniform (fun i => (X i)ᵀ)) (hw' : Uniform (fun i => (W i)ᵀ)) :
    373 ≤ Fintype.card R + Fintype.card S := by
  obtain ⟨e,b,c,p⟩ := hx
  obtain ⟨z,l,g,q⟩ := hw
  obtain ⟨z',l',g',q'⟩ := hx'
  obtain ⟨e',b',c',p'⟩ := hw'
  have := costEq p q p' q'
  rcases le_total (z'-e') (z-e) with le|le
  · have := orderedScores h p q p' q' le
    omega
  · have := orderedScores h.flip p' q' p q le
    omega

theorem bundled373 (A : Family K Block R) (Y : Corner → Matrix R Block K)
    (Z : Corner → Matrix Block S K) (B : Family K S Block)
    (h : ∀ a b c d, (A a * Y d + Z d * B a) b c = Target K a b c d) :
    373 ≤ Fintype.card R + Fintype.card S := by
  have free := changeInputs (liftSlices (scalar K) A Y Z B h) _ (invertible K)
  have p := genericSymm A
  have q := genericSymm B
  exact slices373 free p.uniform q.uniform p.transpose.uniform q.transpose.uniform

theorem grid373 {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
    (ha : Fintype.card A = 2) (N : I → Net true A K) (P : J → Net false A K)
    (h : groupT N + groupT P = matching Full A K) : 373 ≤ total N + total P := by
  obtain ⟨A',Y,Z,B,hb⟩ := bundle ha N P h
  rw [← size, ← size]
  exact bundled373 A' Y Z B hb
#print axioms orderedScores
#print axioms bundled373
#print axioms grid373
end BinaryGrid
