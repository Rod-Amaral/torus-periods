import TorusFiveArborPerfectEncode
import TorusTreeField
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

def Branch (B:ι→ι→Prop) (S:Finset ι) := ∀u∈S,∀v∈S,B u v

def Step (R B:ι→ι→Prop) (S:Finset ι) :=
  ∃(α κ:Type) (_:Fintype κ) (L:α→κ→κ) (X:ι→κ), Unique L ∧ SmallRule L X S R ∧
    ∀u∈S,∀v∈S,X u=X v → B u v

theorem tree (F:ℕ→ι→ι→Prop) (A:∀j<m,∀S⊆E,Branch (F j) S → Step R (F (j+1)) S)
    (Z:∀S⊆E,Branch (F m) S → Perfect R S) (B:Branch (F 0) E) : Perfect R E :=by
  suffices U:∀k j,k+j=m → ∀T⊆E,Branch (F j) T → Perfect R T from
    U m 0 (Nat.add_zero _) E (Subset.refl _) B
  intro k
  induction k with
  | zero =>
    intro j J T L C
    rw [zero_add] at J
    subst j
    exact Z T L C
  | succ k ih =>
    intro j J T L C
    obtain ⟨α,κ,I,P,W,H,V,Y⟩:=A _ (by omega:j<m) T L C
    let _:Fintype κ:=I
    apply V.join H
    intro S U Q
    apply ih (j+1) (by omega) S (U.trans L)
    intro x X y Y₁
    exact Y _ (U X) _ (U Y₁) (Q x X y Y₁)

abbrev Dir (p:ℕ) := Option (ZMod p)
abbrev Plane (p:ℕ) := ZMod p × ZMod p

def axisMap (p:ℕ) : Dir p→Plane p→Plane p
  | none,x=>(x.1,0)
  | some s,x=>(x.2-s*x.1,0)

theorem axes (p:ℕ) [Fact p.Prime] : Unique (axisMap p):=by
  intro a b N x y A B
  have K:=congrArg Prod.fst A
  have Y:=congrArg Prod.fst B
  cases a <;> cases b <;> simp only [axisMap] at K Y
  · exact False.elim (N rfl)
  · exact Prod.ext K (sub_left_inj.mp (K ▸ Y))
  · exact Prod.ext Y (sub_left_inj.mp (Y ▸ K))
  rename_i a b
  have L:a≠b:=fun H=>N (by rw [H])
  have W:(a-b)*(x.1-y.1)=0:=by linear_combination Y-K
  have V:=sub_eq_zero.mp ((mul_eq_zero.mp W).resolve_left (sub_ne_zero.mpr L))
  rw [V] at K
  exact Prod.ext V (sub_left_inj.mp K)

end Torus.Decomposition
