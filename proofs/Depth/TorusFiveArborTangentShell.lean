import TorusFiveArborTangentKraft
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}
open Torus.Chain.Canopy.Energy Torus.Chain.Divide Torus.Pencil.Arbor.Depth
variable {S : Finset ℕ} {l c : ℕ}

/-- The last two input digits have some freedom at output digit m. -/
def mixed (p m : ℕ) (z : ℕ → ℤ) (u : ℕ) :=
  ∃ y < p^(m+1), u ≡ y [MOD p^(m-1)] ∧ ¬ (p:ℤ)^(m+1) ∣ z y - z u

def mosaic (p m : ℕ) (z : ℕ → ℤ) := (range (p^m)).filter (mixed p m z)

omit [Fact p.Prime] in
theorem mixed.choose (X : u<p^(m+1)) (A : mixed p m z u) (v : ℕ) :
    ∃ y < p^(m+1), u ≡ y [MOD p^(m-1)] ∧ ¬ (p:ℤ)^(m+1) ∣ z y - z v := by
  by_cases D : (p:ℤ)^(m+1) ∣ z u - z v
  · obtain ⟨y,Y,E,H⟩ := A
    exact ⟨y,Y,E,fun K => H (by simpa using dvd_sub K D)⟩
  exact ⟨u,X,Nat.ModEq.refl _,D⟩

theorem narrow (X : u<p^m) (Z : #(shades (paint p m z u)) < 2)
    (K : Together p m z (range (p^(m+1)))) (Y : v<p^(m+1)) (D : u ≡ v [MOD p^m]) :
    (p:ℤ)^(m+1) ∣ z v - z u := by
  obtain ⟨r,R,i,rfl⟩ := split_slot Y
  have E : u=r := by
    have B : r ≡ slot p m r i [MOD p^m] := by simp [Nat.ModEq,slot]
    simpa [Nat.ModEq,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt R] using D.trans B.symm
  subst r
  have T : paint p m z u i = paint p m z u 0 :=
    card_le_one.mp (Nat.le_of_lt_succ Z)
      _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ (0 : F)))
  apply equal_tint (K u (mem_range.mpr
    (X.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega)))) _ (mem_range.mpr Y))
  simpa [paint,show slot p m u 0=u by simp [slot]] using T

theorem shell (X : u<p^m) (Z : #(shades (paint p m z u)) < 2)
    (K : Together p m z (range (p^(m+1))))
    (B : u ∈ mosaic p m z) (R : rich p m (mosaic p m z) u) (D : j<m) :
    ∃ y < p^(m+1), Exact p j ((y:ℤ)-u) ∧ Exact p m (z y - z u) := by
  have P := Nat.pow_le_pow_right (prime p).pos (show m≤m+1 by omega)
  have L := X.trans_le P
  by_cases V : j < m-1
  · obtain ⟨v,Y,W⟩ := R j D
    obtain ⟨A,C⟩ := mem_filter.mp Y
    obtain ⟨y,J,I,Q⟩ := C.choose ((mem_range.mp A).trans_le P) u
    exact ⟨y,J,diff_away I (Nat.ModEq.refl u) V W,
      K _ (mem_range.mpr L) _ (mem_range.mpr J),Q⟩
  obtain ⟨y,Y,T,Q⟩ := (mem_filter.mp B).2
  have G := Nat.modEq_iff_dvd.mp T
  rw [Nat.cast_pow,show m-1=j by omega] at G
  refine ⟨y,Y,⟨G,fun I => Q (narrow X Z K Y ?_)⟩,
    K _ (mem_range.mpr L) _ (mem_range.mpr Y),Q⟩
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,show m=j+1 by omega]
  exact I


theorem mono_high (O : 2<p) (H : Feasible p (m+1) n z)
    (K : Together p m z (range (p^(m+1))))
    (B : u ∈ mosaic p m z) (R : rich p m (mosaic p m z) u)
    (Z : #(shades (paint p m z u)) < 2) :
    ∃ g, m ≤ g ∧ DeepAt p m (m+1) g z u := by
  have X := mem_range.mp (mem_filter.mp B).1
  obtain ⟨g,_,G,N,_,C⟩ := extremal (a:=0) O (by simpa using H : Feasible p (0+m+1) n z) X
  rw [zero_add] at G N C
  have P : 0<g := by
    by_contra! L
    rw [show g=0 by omega] at N
    apply N
    intro x A T y Y j J W
    have D : u ≡ x [MOD p^m] := T
    have E : x ≡ y [MOD p^m] := by
      rw [Nat.modEq_iff_dvd,Nat.cast_pow]
      exact (pow_dvd_pow _ J).trans W
    by_cases V : m < j
    · have R : x ≡ y [MOD p^(m+1)] := by
        rw [Nat.modEq_iff_dvd,Nat.cast_pow]
        exact (pow_dvd_pow _ V).trans W
      rw [Nat.ModEq.eq_of_lt_of_lt R A Y,sub_self]
      exact dvd_zero _
    rw [show j=m by omega]
    simpa using dvd_sub (narrow X Z K Y (D.trans E)) (narrow X Z K A D)
  refine ⟨g,?_,G⟩
  by_contra! L
  obtain ⟨y,Y,W,T⟩ := shell X Z K B R (by omega:m-g<m)
  apply C _ Y _ (by omega) W
  rwa [Nat.sub_add_cancel L.le]


theorem mono_long (O : 2<p) (H : Feasible p (m+1) n z)
    (K : Together p m z (range (p^(m+1))))
    (B : u ∈ mosaic p m z) (R : rich p m (mosaic p m z) u)
    (Z : #(shades (paint p m z u)) < 2) : long_pair p m z u := by
  obtain ⟨g,D,G⟩ := mono_high O H K B R Z
  have X := mem_range.mp (mem_filter.mp B).1
  refine ⟨0,1,one_ne_zero,(pow_dvd_pow _ (Nat.add_le_add_left D m)).trans
    (G _ (slot_lt X _) (by simp [slot,Nat.ModEq]) _ (slot_lt X _) m le_rfl ?_)⟩
  exact (slot_exact (one_ne_zero : (1:F)≠0)).1

end
end Torus.Chain.Canopy.Tangent
