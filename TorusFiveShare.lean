import TorusFiveMacro

/-! If two blocks have a common third digit, an occurrence there
    cannot have a fixed fifth digit in addition to the fourth one. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G H : Cluster T 2 a} {i j : K} {f g : K → K}

theorem fixed.reject (p : G.fixed f) (ht : Valid T) (hi : i ∈ G.rows)
    (fix : ∀ k, (G.next f i k:K)=G.nextValue f i) {s : K}
    (out : ∀ k, Outside T (G.idx i k) 3 s) : False := by
  let R : Cluster T 3 (a+5^2*rep G.b) := p.child le_rfl (f i)
  have m : i ∈ R.rows := mem_filter.mpr ⟨hi,rfl⟩
  have dv (k : K) := five_dvd (R.Z i k-rep (G.nextValue f i)) (by
    rw [Int.cast_sub,cast_rep,sub_eq_zero];exact fix k)
  choose W w using dv
  let L : Terminal T := {
    idx := R.idx i
    W := W
    dx := R.horiz i
    dy := fun k l => by rw [R.vert m];linear_combination 625*w l-625*w k
  }
  exact L.no_outside ht (s:=s) out

theorem fixed.share (p : G.fixed f) (q : H.fixed g) (ht : Valid T)
    (diff : H.x ≠ G.x) (eq : H.b=G.b) (hi : i ∈ G.rows) (hj : j ∈ H.rows)
    (fix : ∀ k, (G.next f i k:K)=G.nextValue f i) : False := by
  apply p.reject ht hi fix (s:=(g j-f i)/(H.x-G.x))
  intro k
  let u := ((H.idx j 0).val:ℤ)-(G.idx i k).val
  have e : (u:K) = H.x-G.x := by
    unfold u
    rw [H.loc,G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [e];exact sub_ne_zero.mpr diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨v,hv⟩
    exact un (by rw [hv];simp [show (25:K) = 0 by decide])
  apply cover (d:=3) (j:=0) (v:=H.Z j 0-G.Z i k) out (by simp [u]) _ un
  · rw [e,Int.cast_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)]
    change H.val j 0-G.val i k=_
    rw [q j hj,p i hi]
  rw [G.value hi,H.value hj,eq]
  ring

theorem fixed.shared_equal (p : G.fixed f) (q : H.fixed g) (ht : Valid T)
    (diff : H.x ≠ G.x) (eq : H.b=G.b) (other : H.rows.Nonempty)
    {i j : K} (hi : i ∈ G.rows) (hj : j ∈ G.rows) : f j=f i := by
  obtain ⟨l,hl⟩ := other
  by_contra e
  exact p.share q ht diff eq hi hl (p.raise_in ht hi hj e)

theorem fixed.inj (p : G.fixed f) (ht : Valid T) (stable : G.StableAt f) :
    Set.InjOn f ↑G.rows := by
  intro i hi j hj e
  by_contra ne
  let R : Cluster T 3 (a+5^2*rep G.b) := p.child le_rfl (f i)
  have m : i ∈ R.rows := mem_filter.mpr ⟨hi,rfl⟩
  have n : j ∈ R.rows := mem_filter.mpr ⟨hj,e.symm⟩
  obtain ⟨k,hk⟩ := R.varies ht m n (Ne.symm ne) (G.nextValue f i)
  exact hk (stable i hi k)

#print axioms fixed.inj
#print axioms fixed.shared_equal
end Torus.Five.Profile.Cluster
