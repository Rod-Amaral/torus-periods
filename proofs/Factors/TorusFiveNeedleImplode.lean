import TorusFiveNeedlePiece
import TorusFiveNeedleTop

/-! A set of p+2 affine points with only horizontal triples. -/
namespace Torus.Needle
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
open Torus.Pencil (h factors cut homogeneous wr wr_sum integrate)
variable {x y : ι → ZMod p}


theorem ArraySet.impossible {u f : ι → ZMod p} (A:ArraySet u f) : False := by
  classical
  have exists_piece (y) : ∃ H K, y ∈ univ.image f → Piece f y H K := by
    by_cases hy : y ∈ univ.image f
    · obtain ⟨H,K,ok⟩ := piece f y (A.short hy).le (A.vanish hy)
      exact ⟨H,K,fun _ => ok⟩
    exact ⟨0,0,fun h => (hy h).elim⟩
  choose H K given using exists_piece
  have sz := A.size
  let S := univ.image f
  let G := ∑ y ∈ S, K y
  have div : whole f ∣ G - 1 := by
    rw [← all_blocks]
    apply prod_dvd_of_coprime (fun _ _ _ _ ne => coprime f ne)
    intro x hx
    unfold G
    rw [← sum_erase_add S K hx,add_sub_assoc]
    exact dvd_add (dvd_sum (fun y hy => (given y (mem_erase.mp hy).2).vanish x
      (mem_erase.mp hy).1.symm)) (given x hx).match_y
  have ub : G.natDegree ≤ Fintype.card ι - 1 :=
    natDegree_sum_le_of_forall_le _ _ (fun y hy => (given y hy).degK)
  have hp := (prime p).two_le
  have one : G = 1 := by
    by_contra hn
    have le := natDegree_le_of_dvd div (sub_ne_zero.mpr hn)
    rw [deg_whole] at le
    have h := le.trans (natDegree_sub_le G 1)
    rw [natDegree_one] at h
    omega
  let Q := ∑ y ∈ S, H y
  have lq : Q.natDegree ≤ Fintype.card ι - 1 :=
    natDegree_sum_le_of_forall_le _ _ (fun y hy => (given y hy).degH)
  have roots (i) : eval (f i) Q = 0 := by
    unfold Q
    change evalRingHom (f i) (∑ y ∈ S, H y) = 0
    rw [map_sum]
    exact sum_eq_zero fun y hy => (given y hy).roots _ (mem_image_of_mem f (mem_univ i))
  have eq : wr (whole f) Q = whole f := by
    unfold Q
    rw [wr_sum]
    calc
      _ = ∑ y ∈ S, whole f * K y := sum_congr rfl fun y hy => (given y hy).identity
      _ = whole f * G := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [one,mul_one]

  have deg : (whole f).natDegree=p+2 := (deg_whole f).trans A.size
  apply top _ _ deg (by omega) eq
  by_contra! h
  have zero := Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f:=fun i : ↥S => i.val) Subtype.val_injective
  have z : Q=0 := by
    apply zero
    · intro i
      obtain ⟨j,_,e⟩ := mem_image.mp i.property
      rw [←e];exact roots j
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le h A.rows
  rw [z,wr,map_zero,mul_zero,mul_zero,sub_zero] at eq
  rw [←eq,natDegree_zero] at deg
  omega

#print axioms ArraySet.impossible
end
end Torus.Needle
