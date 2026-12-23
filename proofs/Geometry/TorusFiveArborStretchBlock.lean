import TorusFiveArborStretchApart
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

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

noncomputable def repaired (p a e:ℕ) [Fact p.Prime] (z:ℕ→ℤ):ℕ→ℤ:=
  replace z (fun _=>origin p) (amend p a (e+1) z) e

theorem correct (odd:2<p) (ha:0<a)
    (H:Feasible p (a+1) (a+(e+1+1)+2) z)
    (Q:Common p a (e+1) z) (R:Apart p a (e+1) z) (F:Few p a (e+1) z):
    Feasible p a (a+(e+1+1)) (repaired p a e z) ∧
      Short p a (e+1+1) (repaired p a e z):=by
  have E:Rows.graph p a z=row z (fun _=>origin p):=by
    funext x
    exact (point _).symm
  have V:=avoids (φ:=amend p a (e+1) z) odd H Q R F (fun _ B=>unchanged B)
  have W:=all_pairs odd ha H Q R
  rw [E] at V W
  exact ⟨Column.free H.lip V,Column.short (avoidsPairs.mp W)⟩

theorem ternary (ha:0<a) (H:Feasible 3 (a+1) (a+(e+1+1)+2) z)
    (Q:Common 3 a (e+1) z) (R:Apart 3 a (e+1) z):
    Block 3 a (a+(e+1+1)):=
  ⟨_,rfl,_,correct (by decide) ha H Q R (few ha H Q)⟩

theorem stretch_iff (ha:0<a):
    (∃z,Feasible 3 (a+1) (a+(e+1+1)+2) z ∧
      Common 3 a (e+1) z ∧ Apart 3 a (e+1) z) ↔ Block 3 a (a+(e+1+1)):=by
  constructor
  · rintro ⟨_,H,Q,R⟩
    exact ternary ha H Q R
  intro B
  obtain ⟨z,H,K,S⟩:=(splitting (d:=e+1) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨B,(onePrice (by decide:2<3)).le⟩
  refine ⟨z,H,?_,?_⟩
  · intro i I
    have V:DeepAt 3 a (a+1) (e+1+1) z i:=fun _ hx _=>K _ hx
    exact (lastClass I).mpr (V.lower (Nat.le_succ _))
  intro i I j J t T Z
  rw [add_assoc t]
  exact S _ I _ J _ (by omega) Z

theorem stretch729 :
    (∃z,Feasible 3 6 14 z ∧ Common 3 5 6 z ∧ Apart 3 5 6 z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (stretch_iff (a:=5) (e:=5) (by decide)).trans (block_iff (d:=6))

theorem conclude (H:Feasible 3 6 14 z) (Q:Common 3 5 6 z) (R:Apart 3 5 6 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨v,V,_,M⟩:=stretch729.mp ⟨z,H,Q,R⟩
  exact shorter729 V M

#print axioms correct
#print axioms stretch_iff
#print axioms stretch729
#print axioms conclude

end Stretch

end Column

end Repair

end Torus.Compression
