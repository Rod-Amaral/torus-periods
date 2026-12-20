import TorusPencilPiece

/-! No nonzero slope is missing from a nonconstant graph with distinct
nonzero slopes through each point over a prime field. -/
namespace Torus.Pencil
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem assemble {f : ZMod p → ZMod p} (active : Active f)
    (H K : ZMod p → (ZMod p)[X]) (given : ∀ y ∈ univ.image f, Piece f y (H y) (K y)) :
    False := by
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
  have ub : G.natDegree ≤ p-1 :=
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
  have lq : Q.natDegree ≤ p-1 :=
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
  obtain ⟨i,j,hij⟩ := active
  exact impossible _ _ (deg_whole f) (by omega : Q.natDegree < p) eq hij (roots i) (roots j)

/-- Every nonzero direction occurs. Horizontal triples are allowed. -/
theorem all_slopes {f : ZMod p → ZMod p} (active : Active f)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i)) {r : ZMod p} (nr : r ≠ 0) :
    ∃ i j, j ∈ outside f i ∧ slope f i j = r := by
  classical
  by_contra! avoid
  have exists_piece (y) : ∃ H K, y ∈ univ.image f → Piece f y H K := by
    by_cases hy : y ∈ univ.image f
    · obtain ⟨H,K,ok⟩ := piece f y (missing active inj nr avoid y hy)
      exact ⟨H,K,fun _ => ok⟩
    exact ⟨0,0,fun h => (hy h).elim⟩
  choose H K ok using exists_piece
  exact assemble active H K ok

theorem no_gap {f : ZMod p → ZMod p} (active : Active f)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i))
    {s : Finset (ZMod p)} (nz : 0 ∉ s)
    (maps : ∀ i, Set.MapsTo (slope f i) ↑(outside f i) ↑s) :
    s = units p := by
  ext r
  rw [mem_units]
  refine ⟨fun h e => nz (e ▸ h), fun nr => ?_⟩
  obtain ⟨i,j,hj,rfl⟩ := all_slopes active inj nr
  exact maps i hj

#print axioms all_slopes
#print axioms no_gap
end
end Torus.Pencil
