import TorusFiveArborFlowFormula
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

variable [Fintype κ] {L:κ→(ι→ZMod p)→ZMod p} {v:κ→ZMod p}

theorem coordinates [Fintype ι] {h:(ι→ZMod p)→ZMod p} (H:Form h):
    constant h ↔ ∀i,h (axis p i)=h 0:=by
  refine ⟨fun B _=>B _,?_⟩
  intro B x
  let restrict (M:Finset ι):ι→ZMod p:=fun i=>if i∈M then x i else 0
  have K (M:Finset ι):h (restrict M)=h 0:=by
    induction M using Finset.induction_on with
    | empty =>simp [restrict,Pi.zero_def]
    | @insert i M I ih =>
      have E:restrict (insert i M)=move (restrict M) (axis p i) (x i):=by
        funext j
        by_cases J:j=i
        · subst j
          simp [restrict,I,axis,move]
        simp [restrict,J,axis,move]
      rw [E,H _ _ _,B,sub_self,mul_zero,add_zero,ih]
  simpa [restrict] using K univ

noncomputable def coefficient (L:κ→(ι→ZMod p)→ZMod p) (j:κ) (i:ι):ZMod p:=
  L j (axis p i)-L j 0

theorem balance [Fintype ι] (H:∀j,Form (L j)):
    v∈flows L ↔ ∀i,∑j,v j*coefficient L j i=0:=by
  rw [flows,mem_filter,and_iff_right (mem_univ _),coordinates (formMix H v)]
  apply forall_congr'
  intro i
  simp only [mix,coefficient,mul_sub,sum_sub_distrib,sub_eq_zero]

theorem trivial (L:κ→(ι→ZMod p)→ZMod p):0∈flows L:=
  mem_filter.mpr ⟨mem_univ _,fun _=>by simp [mix]⟩

theorem independent [Fintype ι] (H:∀j,Form (L j))
    (I:∀v:κ→ZMod p,(∀i,∑j,v j*coefficient L j i=0) → v=0):
    ∃x,∀j,L j x≠0:=by
  rw [possible H]
  have E:flows L={0}:=by
    ext v
    exact ⟨fun A=>mem_singleton.mpr (I v ((balance H).mp A)),
      fun B=>by rw [mem_singleton.mp B];exact trivial _⟩
  rw [score,E,sum_singleton]
  have P:0<(p:ℤ)-1:=by have:=(prime p).one_lt;omega
  simp only [weight,mix,Pi.zero_apply,zero_mul,sum_const_zero,psi,ite_true,prod_const,card_univ]
  positivity

#print axioms balance
#print axioms independent

end Flow

end Repair

end Torus.Compression
