import TorusFiveRowDiagonal
namespace Torus.RowGraph
open Finset
variable {p t : ℕ} [Fact p.Prime] {I D : Type}
local notation "F" => ZMod p

abbrev Powers (t : ℕ) := (i : Fin t) × Fin (i.val+1)

theorem powers_card (t : ℕ) : 2*Fintype.card (Powers t) = t*(t+1) := by
  simp only [Powers,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n => n+1),sum_add_distrib,sum_const,card_range,
    smul_eq_mul,mul_one,mul_comm 2,add_mul,sum_range_id_mul_two]
  cases t <;> simp
  ring

def sample {t : ℕ} (X Y : I → F) (ij : Powers t) : I → F :=
  fun i => X i ^ ij.2.val * Y i ^ (ij.1.val-ij.2.val)

def space (X Y : I → F) (t : ℕ) :=
  Submodule.span F (Set.range (sample (t:=t) X Y))

theorem monomial (X Y : I → F) {k l t : ℕ} (h : k+l<t) :
    (fun i => (X i)^k*(Y i)^l) ∈ space X Y t := by
  apply Submodule.subset_span
  refine ⟨⟨⟨k+l,h⟩,⟨k,by simp⟩⟩,?_⟩
  funext i
  simp [sample]

theorem affine_mul {X Y g : I → F} (a b c : F) (m : g∈space X Y t) :
    (fun i => (a*X i + b*Y i + c)*g i) ∈ space X Y (t+1) := by
  unfold space at m
  induction m using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨⟨d,hd⟩,⟨k,hk⟩⟩,rfl⟩ := hz
    change k<d+1 at hk
    have z₁ := (space X Y (t+1)).smul_mem a
      (monomial X Y (k:=k+1) (l:=d-k) (by omega))
    have z₂ := (space X Y (t+1)).smul_mem b
      (monomial X Y (k:=k) (l:=d-k+1) (by omega))
    have z₃ := (space X Y (t+1)).smul_mem c
      (monomial X Y (k:=k) (l:=d-k) (by omega))
    convert (space X Y (t+1)).add_mem ((space X Y (t+1)).add_mem z₁ z₂) z₃ using 1
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sample,pow_succ]
    ring
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact (space X Y (t+1)).zero_mem
  | add x y _ _ hx hy =>
    convert (space X Y (t+1)).add_mem hx hy using 1
    funext j
    simp only [Pi.add_apply,mul_add]
  | smul s x _ hx =>
    convert (space X Y (t+1)).smul_mem s hx using 1
    funext j
    exact mul_left_comm _ _ _

#print axioms affine_mul
end Torus.RowGraph
