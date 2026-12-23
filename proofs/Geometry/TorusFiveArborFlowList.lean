import TorusFiveArborFlowBalance
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Flow
variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

def Listed (F:Finset (Event ι p)):Prop:=∀S∈F,S=Set.univ ∨ Equation S

structure Gives (F:Finset (Event ι p)) (L:F→(ι→ZMod p)→ZMod p):Prop where
  form:∀j,Form (L j)
  target:∀j:F,∀x,x∈j.val ↔ L j x=0

theorem row (H:S=Set.univ ∨ Equation S):
    ∃f:(ι→ZMod p)→ZMod p,Form f ∧ ∀x,x∈S ↔ f x=0:=by
  rcases H with rfl|⟨i,j,l,m,c,_,_,rfl⟩
  · exact ⟨fun _=>0,fun _ _ _=>by simp,fun _=>by simp⟩
  refine ⟨fun x=>x l-x i-m*(x j-x i)-c,?_,fun _=>sub_eq_zero.symm⟩
  intro x y t
  dsimp only [move,Pi.zero_apply]
  ring

theorem Listed.build (P:Listed F):∃L,Gives F L:=by
  choose L K E using fun j:F=>row (P _ j.property)
  exact ⟨L,K,E⟩

noncomputable def matrix (P:Listed F):F→(ι→ZMod p)→ZMod p:=Classical.choose P.build

theorem cert (P:Listed F):Gives F (matrix P):=Classical.choose_spec P.build

variable {L:F→(ι→ZMod p)→ZMod p}

theorem Gives.avoid (H:Gives F L):
    Avoids F x ↔ ∀j,L j x≠0:=by
  refine ⟨fun B j K=>B _ j.property ((H.target j x).mpr K),?_⟩
  exact fun B S T K=>B ⟨_,T⟩ ((H.target ⟨_,T⟩ x).mp K)

variable [Fintype ι]

theorem Gives.iff (H:Gives F L):
    (∃x,Avoids F x) ↔ 0<score L:=by
  rw [←possible H.form]
  exact exists_congr fun _=>H.avoid

theorem counts (H:Gives F L):
    (((univ.filter (Avoids F)).card:ℤ)*((p:ℤ)^F.card*(p-1)))=
      (p:ℤ)^Fintype.card ι*score L:=by
  have K:univ.filter (Avoids F)=legal L:=by
    ext x;rw [legal,mem_filter,mem_filter];exact and_congr Iff.rfl H.avoid
  rw [K,←formula H.form,Fintype.card_coe]

theorem listLines (r s p a b:ℕ) [Fact p.Prime] (g:ι→Point):
    Listed (lines r s p a b g):=by
  intro S T
  obtain ⟨_,_,_,ij,il,jl,_,L,rfl⟩:=lineSet T
  exact line_shape il ij jl L

#print axioms Gives.iff
#print axioms counts
#print axioms listLines

end Flow

end Repair

end Torus.Compression
