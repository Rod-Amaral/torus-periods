import TorusFiveChild

/-! Conditions on the second and third digits of any valid table. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b : K}

theorem first (x : K) : (P.section0 x).fixed (P.F x) := fun _ _ _ => P.lowVal _ _ _

theorem clean (ht : Valid T) (x : K) : Clean (P.F x) :=
  fun i j k => (P.first x).clean ht (i:=i) (j:=j) (k:=k)
    (mem_univ _) (mem_univ _) (mem_univ _)

theorem shift (x i k : K) : (P.section0 x).next (P.F x) i k = P.Z x i k := by
  change (rep (P.F x i)+5*P.Z x i k-rep (P.F x i))/5=P.Z x i k
  rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ (by decide : (5:ℤ) ≠ 0)]

theorem active_row (ht : Valid T) (act : P.active x) (i k : K) :
    (P.Z x i k:K)=P.A x i := by
  obtain ⟨j,e⟩ := P.different act (P.F x i)
  have w := (P.first x).raise_in ht (i:=i) (j:=j) (mem_univ _) (mem_univ _) e k
  rw [Cluster.nextValue,P.shift,P.shift] at w
  exact w

theorem second (ht : Valid T) (act : P.active x) (b : K) :
    (P.section1 x b).fixed (P.A x) := fun i _ k => P.active_row ht act i k

theorem rows_mem : i ∈ (P.section1 x b).rows ↔ P.F x i=b :=
  by change i ∈ fiber (P.F x) b ↔ _;simp [fiber]

theorem further (ht : Valid T) (act : P.active x) (diff : y ≠ x)
    (change : P.F y j ≠ b) : (P.section1 x b).StableAt (P.A x) := by
  obtain ⟨s,sn,p⟩ := Cluster.join_exists (G:=P.section1 x b) (H:=P.section1 y (P.F y j))
    diff change
  exact (P.second ht act b).from_join ht p sn ⟨j,P.rows_mem.mpr rfl⟩

theorem active_pair (ht : Valid T) (act : P.active x) (diff : y ≠ x)
    (other : P.active y) (b : K) : (P.section1 x b).StableAt (P.A x) := by
  obtain ⟨j,hj⟩ := P.different other b
  exact P.further ht act diff hj

#print axioms clean
#print axioms active_pair
end Torus.Five.Profile.Board
