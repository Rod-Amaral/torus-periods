import TorusFiveArborViewConic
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

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

open Trine
variable {r₀ u₀ t₀ c₀ i₁ j₁ k₁:ZMod p} {ρ:ℕ≃ℕ}

def Sparse (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop:=
  views p a d z x=∅ ∧ (forbidden p a d z x).card*(members p a d z x).card.choose 2<p

def Limited (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop:=
  (members p a d z x).card≤3 ∧ ∀q r,external p a d z x q → external p a d z x r → q=r

def Treat (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop:=
  Spread (members p a d z x) (last p a d z) ∨ Sparse p a d z x ∨
    (5<p ∧ p%3=2 ∧ Limited p a d z x)

theorem sparse (S:Sparse p a d z x):∃B,Board p a d z x B:=by
  obtain ⟨c,C⟩:=missing distinct S.2
  refine ⟨_,?_,conic distinct c,?_,?_⟩
  · have H:=C 0 (mem_insert_self ..)
    simpa [Spread,axis] using H
  · intro s U
    exact C _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,U⟩))
  intro s U
  rw [S.1] at U
  exact False.elim (notMem_empty _ U)

theorem nowhere_seen (P:3<p) (C:(members p a d z x).card≤3)
    (Q:¬∃q,external p a d z x q):Sparse p a d z x:=by
  constructor
  · exact eq_empty_iff_forall_notMem.mpr fun s D=>Q ⟨s,outer_of_mem D⟩
  have B:forbidden p a d z x={0}:=by
    ext q
    simp [forbidden,show ¬external p a d z x q from fun T=>Q ⟨_,T⟩]
  rw [B,card_singleton,one_mul]
  have V:∀n:ℕ,n≤3 → n.choose 2≤3:=by
    intro n E
    interval_cases n <;>decide
  exact lt_of_le_of_lt (V _ C) P

theorem Treat.board (T:Treat p a d z x) (X:x<p^(a+1))
    (H:Feasible p (a+1) (a+1+(d+1)) z) (A:Apart p a d z):
    ∃F,Board p a d z x F:=by
  rcases T with C|S|⟨P,M,U,L⟩
  · exact ⟨_,untouched H C⟩
  · exact sparse S
  by_cases Q:∃q,external p a d z x q
  · obtain ⟨q,B⟩:=Q
    apply single H P M U B _ (fun t W=>L t q W B)
    obtain ⟨R,V,rfl⟩:=B
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (V.nz A X)
  exact sparse (nowhere_seen (by omega) U Q)

theorem repairs (D:0<d) (H:Feasible p (a+1) (a+1+(d+1)) z) (A:Apart p a d z)
    (B:∀x<p^(a+1),Treat p a d z x):Possible p a d z:=
  Ready.possible D H A (ready_iff.mpr (fun _ X=>(B _ X).board X H A))

theorem freed (D:0<d) (H:Feasible p (a+1) (a+1+(d+1)) z)
    (A:Omits p a d z q) (B:∀x<p^(a+1),Treat p a d (translate p d q z) x):
    Frees p a d z q:=by
  rw [←Nat.add_assoc] at H
  have F:=Torus.Chain.shear (a:=a+1) (d:=d) H q
  rw [Nat.add_assoc (a+1) d 1] at F
  exact (frees_iff _).mpr (repairs D F ((apart_iff _).mpr A) B)

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
