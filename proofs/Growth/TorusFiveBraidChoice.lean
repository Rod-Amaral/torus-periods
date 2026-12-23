import TorusFiveBraidRows

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

variable (g:ZMod p→ZMod p)

noncomputable def Board.pick (t:ZMod p) :=
  part univ (fun i=>B.X i-g (B.Y i)) t

theorem Board.pick_iff {t:ZMod p} {i} :
    i∈B.pick g t ↔ B.X i=g (B.Y i)+t := by
  simp only [Board.pick,mem_part,mem_univ,true_and]
  exact sub_eq_iff_eq_add'

theorem Board.choiceCap (co:Nat.Coprime 2 (p*n)) (ha:1≤a) (t:ZMod p) (m)
    (e : Fin m ≃ ↥(B.pick g t)) :
    Cap (W a) (H a) (fun i => B.f (e i)) := by
  intro i j k ij ik jk L
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  obtain ⟨_,r,hi,hj,hk⟩:=B.within co ha L
  exact no_three r (fun z=>g z+t) hi hj hk (inj.ne ij) (inj.ne ik) (inj.ne jk)
    ((B.pick_iff g).mp (e i).property) ((B.pick_iff g).mp (e j).property)
    ((B.pick_iff g).mp (e k).property)

theorem Board.pick_size (co:Nat.Coprime 2 (p*n)) (ha:1≤a) (t:ZMod p) :
    (B.pick g t).card=2*W a := by
  have ub (v) (_ : v ∈ (univ : Finset (ZMod p))) : (B.pick g v).card ≤ 2*W a :=
    row_bound (by unfold W;positivity) ⟨_,B.choiceCap g co ha v _ (equivFin (B.pick g v)).symm⟩
  have sum : ∑ v, (B.pick g v).card = ∑ _v : ZMod p, 2*W a := by
    unfold Board.pick
    rw [Average.total]
    simp [Idx,ZMod.card]
    ring
  exact (sum_eq_sum_iff_of_le ub).mp sum t (mem_univ _)

theorem Board.independent (co:Nat.Coprime 2 (p*n)) (ha:1≤a) :
    ∃ e : Ix 2 (a+1) ≃ ↥(univ.filter fun i=>B.X i=g (B.Y i)),
      First (a:=a) (fun j => B.f (e j)) := by
  have sel:B.pick g 0= univ.filter fun i=>B.X i=g (B.Y i) := by
    ext
    simp [Board.pick_iff]
  rw [←sel]
  let e := (equivFinOfCardEq (B.pick_size g co ha 0)).symm
  exact ⟨e,B.choiceCap g co ha 0 _ e⟩

#print axioms Board.independent
end Torus.Paired.Braid
