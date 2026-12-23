import TorusFiveArborBoxSheet
import TorusFiveArborTiltShared
import TorusFiveArborTiltRigid
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

def label (f:ι→Point) (p:ℕ) (i:ι):ℕ:=((f i).2:ZMod p).val

abbrev Rule (e:ℕ→ℕ) (p:ℕ):= {u:ℤ→ℤ // Local (p^e p) u}

noncomputable def hitsAll (S:Finset ℕ) (e:ℕ→ℕ) (f:ι→Point) (V:Finset ι)
    (g:∀p,Rule e p):Finset ι:=
  V.filter fun i=>∀p∈S,(f i).1 ≡ (g p).val (f i).2 [ZMOD ↑(p^e p:ℕ)]

theorem hitsAll_product (e:ℕ→ℕ) (S:Finset ℕ) (f:ι→Point) (V:Finset ι):
    Product S (hitsAll S e f V):=by
  constructor
  · intro c g
    ext x
    rw [hitsAll,hitsAll,mem_filter,mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro P
    simp [patch,P]
  intro T c g x X Y
  obtain ⟨A,B⟩:=mem_filter.mp X
  refine mem_filter.mpr ⟨A,?_⟩
  intro p P
  simp only [patch]
  split
  · exact (mem_filter.mp Y).2 p P
  exact B p P

theorem hitsAll_eq (D:∀p∈S,Nat.Prime p) (e:ℕ→ℕ) (V:Finset ι) (f:ι→Point)
    (g:∀p,Rule e p):
    ∃u,Local (∏p∈S,p^e p) u ∧ pick (∏p∈S,p^e p) u f V=hitsAll S e f V g:=by
  induction S using Finset.induction_on with
  | empty=>
    refine ⟨fun _=>0,fun _ _ _ _ _=>.refl _,?_⟩
    simp [hitsAll,pick,Int.modEq_iff_dvd]
  | @insert p S N ih=>
    have H:=D p (mem_insert_self _ _)
    have G (q) (Q:q∈S):=D q (mem_insert_of_mem Q)
    obtain ⟨v,B,E⟩:=ih G
    have co:(∏q∈S,q^e q).Coprime (p^e p):=by
      apply Nat.coprime_prod_left_iff.mpr
      intro q Q
      exact (((Nat.coprime_primes (G q Q) H).mpr
        (by rintro rfl;exact N Q)).pow_left _).pow_right _
    obtain ⟨u,U,F⟩:=merge (V:=V) (f:=f) co B (g p).2
    rw [prod_insert N,mul_comm]
    refine ⟨u,U,?_⟩
    rw [F,E]
    ext i
    simp only [pick,hitsAll,mem_filter,forall_mem_insert]
    tauto

#print axioms hitsAll_eq

end Box

end Torus.Projection
