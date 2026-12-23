import TorusFiveTwinLine
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
open Torus.Mirror
variable {T : Twin q p f} (F : Frame T)

theorem Twin.selections (R : Q→P) (m n : P) (line : ∀ i:Q, T.Z i (R i)=m*R i+n)
    {i j k:Q} (hi : R i∈T.S.main) (hj : R j∈T.S.main) (hk : R k∈T.S.main)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (T.Y (R j) j-T.Y (R i) i)*(k-i) ≠ (T.Y (R k) k-T.Y (R i) i)*(j-i) := by
  let G (i:Q) := T.S.key (R i) i
  have inj : Function.Injective G := fun _ _ g => (T.S.r _ _).symm.trans
    ((congrArg (fun u => col q (f u)) g).trans (T.S.r _ _))
  have eq {i:Q} (h : R i∈T.S.main) : low q (f (G i))=T.S.z :=
    (T.S.val _ _).trans (mem_filter.mp h).2
  intro e
  apply T.grid.avoid (G i) (G j) (G k) (inj.ne ij) (inj.ne ik) (inj.ne jk)
  · apply restore ((eq hj).trans (eq hi).symm) ((eq hk).trans (eq hi).symm)
    simp only [cell,G,T.S.r,det]
    unfold Twin.Y at e
    linear_combination -e
  apply restore ((T.S.y _ _).trans (T.S.y _ _).symm) ((T.S.y _ _).trans (T.S.y _ _).symm)
  simp only [cell,det,T.S.x]
  unfold Twin.Z at line
  rw [line,line,line]
  ring

omit [Fact q.Prime] in
theorem reflect_ok {s:P} (ok : good s) (b : Bool) : good (mirror b s) := by
  cases b
  · exact ok
  simp [mirror,good,ok.1,sub_ne_zero.mpr ok.2.symm]

include F in
theorem Frame.scene : Nonempty (Scene q p) := by
  obtain ⟨μ,nz,skip⟩ := F.missing
  refine ⟨⟨T.big,T.twin,F.label μ,?_,F.label_ok nz skip,
    fun r => T.Y (F.atRow r),?_,fun s => T.Yquad _,?_⟩⟩
  · intro x y he
    exact F.injective (mul_left_cancel₀ nz ((div_eq_div_iff (F.nz x) (F.nz y)).mp he).symm)
  · intro s t hs ht i e
    exact F.row_inj (T.uniqueY (F.valid hs) (F.valid ht) i e)
  intro t ht b
  let R (i:Q) := F.atRow (mirror b (t*F.label μ i))
  have ok (i) (hi : t*F.label μ i≠1) : R i∈T.S.main :=
    F.valid (reflect_ok ⟨mul_ne_zero ht (F.label_ok nz skip i).1,hi⟩ b)
  obtain ⟨m,n,L⟩ := F.straight μ t b
  intro i j k hi hj hk
  exact Twin.selections R m n L (ok i hi) (ok j hj) (ok k hk)

#print axioms Frame.scene
end Torus.Strips
