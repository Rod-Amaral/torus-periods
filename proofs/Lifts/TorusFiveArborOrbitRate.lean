import TorusFiveArborOrbitSize
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

namespace Last
open Torus.Square
variable {T:ℕ→ZMod 3} {P₀:Finset ℕ}

def Legal (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  (∀x<p^(a+1),(∃S,Outer p a d z x S) → (members p a d z x).card<p) ∧
  ∀x<p^(a+1),∀y<p^(a+1),x≠y → Bundle p a d z x y →
    ∃q:ZMod p,∀S,Outer p a d z x S → q≠(S:ZMod p)

omit [Fact p.Prime] in
theorem unchanged (P:Low p a d z w) (X:x<p^(a+1)):
    members p a d z x=members p a d w x:=by
  ext i
  rw [member,member]
  exact ⟨fun ⟨Y,B⟩=>⟨Y,P.same X Y B⟩,fun ⟨Y,B⟩=>⟨Y,(Screen.reverse P).same X Y B⟩⟩

theorem required (O:2<p) (P:Low p a d z w) (H:Feasible p (a+1) (a+1+(d+1)) w):
    Legal p a d z:=by
  constructor
  · rintro i X ⟨S,A⟩
    rw [unchanged P X]
    exact short_arc O Digit.distinct (Digit.arcs_old H i)
      (Digit.clear_old H (q:=(S:ZMod p)) ⟨S,P.external X A,rfl⟩)
  intro x X y Y I E
  obtain ⟨R,M⟩:=solve (exact_at X Y I E.1) (Int.modEq_iff_dvd.mp (P.same X Y E).2) (a+1+d)
  exact ⟨R,fun S U K=>excluded H X Y I E.1 M (P.external X U)
    ((ZMod.intCast_eq_intCast_iff ..).mp K.symm)⟩

noncomputable def rate (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):ZMod p:=
  Classical.epsilon (fun q:ZMod p=>∀S,Outer p a d z x S → q≠(S:ZMod p))

theorem consistent (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ):coherent p a d z (rate p a d z):=by
  intro i X j Y B
  have E (S:ℤ):Outer p a d z i S ↔ Outer p a d z j S:=⟨B.reverse.transfer,B.transfer⟩
  simp only [rate,E]

theorem unused (A:Legal p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1)) (K:x≠y)
    (B:Bundle p a d z x y) (U:Outer p a d z x S):rate p a d z x≠(S:ZMod p):=
  Classical.epsilon_spec (A.2 _ X _ Y K B) _ U

end Last

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
