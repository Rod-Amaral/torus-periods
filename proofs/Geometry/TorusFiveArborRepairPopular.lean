import TorusFiveArborRepairBlock
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

omit [Fact p.Prime] in
theorem vertical (z:ℕ→ℤ) (ρ:Fin (p^a)→Fin (p^k)):
    NoVertical 1 1 p a (row z ρ):=by
  intro i j _ ij _ _ _ I _
  have K:(index i (ρ i):ℤ)≡↑(index j (ρ j)) [ZMOD (p:ℤ)^a]:=Int.modEq_iff_dvd.mpr I
  have B:=(level i (ρ i)).trans (K.trans (level j (ρ j)).symm)
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at B
  exact ij (Fin.ext (B.eq_of_lt_of_lt i.isLt j.isLt))

omit [Fact p.Prime] in
theorem popular (M:∀i:Fin (p^a),w i.val=z (index i (ρ i)))
    (Q:∀x<p^a,∀y<p^a,x≠y →
      p^k<Local.count p a k e z x (w x)+Local.count p a k e z y (w y)):
    Popular p a k (e+1) (points z) ρ:=by
  intro i j ij
  have V:=Q _ i.isLt _ j.isLt (fun T=>ij (Fin.ext T))
  rw [M i,M j] at V
  exact V.trans_le (Nat.add_le_add (Local.copyCount _ _) (Local.copyCount _ _))

/-- The last digit can still separate columns agreeing modulo p^(a-1). -/
def Apart (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  ∀i<p^a,∀j<p^a,∀t<a-1,Exact p t ((j:ℤ)-i) → ¬(p:ℤ)^(t+d+1)∣w j-w i

theorem room (M:∀i:Fin (p^a),w i.val=z (index i (ρ i))) (A:Apart p a d w):
    Room p a d (row z ρ):=by
  intro i j _
  by_cases L:(p:ℤ)^(a-1)∣(j.val:ℤ)-i.val
  · left
    exact (((level j (ρ j)).sub (level i (ρ i))).of_dvd
      (pow_dvd_pow _ (Nat.sub_le a 1))).dvd_iff.mp L
  obtain ⟨t,T,E⟩:=order_below L
  right
  refine ⟨t,T,(((level j (ρ j)).sub (level i (ρ i))).of_dvd
    (pow_dvd_pow _ (show t≤a by omega))).dvd_iff.mp E.1,?_⟩
  have N:=A _ i.isLt _ j.isLt _ T E
  rw [M j,M i] at N
  simp only [row,points,Tree.pt,←mul_sub,pow_succ' (p:ℤ) (t+(d+1)),
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  rwa [←add_assoc]

theorem equations (ha:0<a) (H:Feasible p (a+k) n z)
    (M:∀i:Fin (p^a),w i.val=z (index i (ρ i)))
    (Q:∀x<p^a,∀y<p^a,x≠y →
      p^k<Local.count p a k e z x (w x)+Local.count p a k e z y (w y))
    (A:Apart p a (e+1) w):
    ∀S∈hazards 1 1 p a (e+1) (row z ρ),Equation S:=by
  have K:Cap (1*p^(a+k)) (1*p^n) (Function.uncurry (points z :
      Fin (p^a)→Fin (p^k)→Point)):=by simpa only [one_mul] using cap H
  have C:Constant 1 1 (points z : Fin (p^a)→Fin (p^k)→Point):=by
    intro i u v
    simp [Int.modEq_iff_dvd]
  exact fun _ T=>genuine (by simp) ha K C (popular M Q) (vertical z ρ) (room M A) T

#print axioms equations

end Column

end Repair

end Torus.Compression
