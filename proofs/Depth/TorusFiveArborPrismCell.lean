import TorusFiveArborPrismSplit
namespace Torus.Chain.Canopy.Prism
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Chain.Canopy.Energy
variable {ι κ : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}
noncomputable section
variable [Fact p.Prime] {r : ZMod p}
open Torus.Chain.Canopy.Last

def cell (p j : ℕ) (f : ι → Point) (u : ι) : ZMod (p^j) × ZMod (p^j) :=
  ((f u).1,(f u).2)

omit [Fact p.Prime] in
theorem cluster_iff :
    cluster (cell p j f) u v ↔ same p j (f u) (f v) := by
  simp only [cluster,cell,Prod.mk.injEq,Energy.same]
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_comm,
    Int.modEq_iff_dvd, Int.modEq_comm, Int.modEq_iff_dvd, Nat.cast_pow]

def cut (r : ZMod p) (f : ι → Point) (u : ι) : ℤ :=
  (f u).2-r.val*(f u).1

def next (j : ℕ) (r : ZMod p) (f : ι → Point) (u : ι) : ZMod p :=
  ↑(cut r f u / (p:ℤ)^j)

def contact (j : ℕ) (r : ZMod p) (f : ι → Point) (u v : ι) :=
  Exact p j ((f v).1-(f u).1) ∧ (p:ℤ)^(j+1) ∣ cut r f v - cut r f u

theorem agree (A : cluster (cell p j f) u v) (B : next j r f v = next j r f u) :
    same p (j+1) (f u) (f v) ∨ contact j r f u v := by
  have E := cluster_iff.mp A
  have W : cut r f v-cut r f u = (f v).2-(f u).2-r.val*((f v).1-(f u).1) := by
    unfold cut;ring
  have D : (p:ℤ)^j ∣ cut r f v-cut r f u := by
    rw [W]
    exact dvd_sub E.2 (dvd_mul_of_dvd_right E.1 _)
  let g (i : ℕ) := if i=0 then cut r f u else cut r f v
  have T : (p:ℤ)^(j+1) ∣ cut r f v-cut r f u := by
    simpa [g] using equal_tint (p:=p) (z:=g) (x:=0) (y:=1) (m:=j)
      (by simpa [g] using D) (by simpa [g,tint,next] using B)
  by_cases L : (p:ℤ)^(j+1) ∣ (f v).1-(f u).1
  · rw [W] at T
    exact Or.inl ⟨L,(dvd_sub_left (dvd_mul_of_dvd_right L _)).mp T⟩
  exact Or.inr ⟨⟨E.1,L⟩,T⟩

theorem refine_cell (j : ℕ) (r : ZMod p) (f : ι → Point) (S : Finset ι) :
    pairs p j f S ≤ p*(pairs p (j+1) f S + twice S (contact j r f)) := by
  have E : pairs p j f S = twice S (cluster (cell p j f)) := by
    simp only [pairs,twice,hit,cluster_iff]
  rw [E]
  apply le_trans (split _ (next j r f) _)
  apply Nat.mul_le_mul_left
  rw [twice,twice,pairs,←sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro v _
  unfold hit
  split
  · rename_i H
    rcases agree H.1 H.2 with K|K <;> simp [K]
  exact Nat.zero_le _


def spent (j : ℕ) (r : ZMod p) (f : ι → Point) (S : Finset ι) :=
  ∑ i ∈ range j, p^i*twice S (contact i r f)

/-- At every resolution each direction either has many earlier hits
    or many pairs still indistinguishable in both coordinates. -/
theorem projection (j : ℕ) (r : ZMod p) (f : ι → Point) (S : Finset ι) :
    S.card^2 ≤ p^j*pairs p j f S + p*spent j r f S := by
  induction j with
  | zero =>
    simp [pairs,hit,Energy.same,sq,spent]
  | succ j ih =>
    apply le_trans ih
    apply le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (refine_cell j r f S)) _)
    rw [spent,spent,sum_range_succ]
    exact le_of_eq (by ring)

end
end Torus.Chain.Canopy.Prism
