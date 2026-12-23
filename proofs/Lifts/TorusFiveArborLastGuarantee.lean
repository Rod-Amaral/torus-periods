import TorusFiveArborLastQuiet
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

omit [Fact p.Prime] in
theorem branch_eq (m:ℕ) (ξ:ZMod p):
    branch (paint p (m+1) z) ξ=paint p m (child z ξ):=by
  funext x α
  exact paint_put _ _ _ _

theorem single_cut (O:2<p) (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (B:¬live m (paint p m z)) (IH:∀w:ℕ→ℤ,Feasible p (m+1) n w →
      Prefix p (m+1) m w → ∃x<p^m,Good p m m w x):
    ∃x<p^m,Good p m (m+1) z x:=by
  by_cases V:Prefix p (m+1) (m+1) z
  · have Q:=quiet_prefix H.lip V
    let w:=Torus.Tree.cut p (m+1) z
    have X:Feasible p (m+1) n w:= (H.raise_height (Nat.le_succ n)).cut Q
    have D:Prefix p (m+1) m w:=by
      intro x hx y hy
      have U:=V x hx y hy
      rw [pow_succ',cut_diff H.lip Q hx hy] at U
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp U
    obtain ⟨x,L,α,β,N,T⟩:=IH w X D
    refine ⟨x,L,α,β,N,?_⟩
    rw [cut_diff H.lip Q (slot_lt L α) (slot_lt L β),←Nat.add_assoc,pow_succ']
    exact mul_dvd_mul_left _ T
  exact single_zoom O H K B V

theorem guaranteed (H:Feasible 3 (m+1) n z) (K:Prefix 3 (m+1) m z):
    ∃x<3^m,Good 3 m m z x:=by
  induction m generalizing z with
  | zero=>exact ⟨0,by decide,Good.start H (by decide) (by decide)⟩
  | succ m ih=>
    have F (i:ZMod 3):Feasible 3 (m+1) n (child z i):=
      (H.raise_height (Nat.le_succ n)).restrict i
    by_cases Q:∀i:ZMod 3,live m (branch (paint 3 (m+1) z) i)
    · obtain ⟨i,U⟩:=unmarked Q
      obtain ⟨x,X,V⟩:=ih (F i) (K.down H.lip i)
      refine ⟨_,put_lt i X,Good.step H (put_lt i X) K (by omega) ?_ (fun A=>U ⟨x,X,A⟩)⟩
      rw [Nat.add_sub_cancel]
      exact V.up H.lip
    push Not at Q
    obtain ⟨i,U⟩:=Q
    rw [branch_eq] at U
    obtain ⟨x,X,V⟩:=single_cut (by decide) (F i) (K.down H.lip i) U (fun _=>ih)
    exact ⟨_,put_lt i X,V.up H.lip⟩

end Three

end Last

end Torus.Chain.Canopy
