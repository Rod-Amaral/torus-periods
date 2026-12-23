import TorusFiveArborFlowSum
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

def mix (L:κ→(ι→ZMod p)→ZMod p) (v:κ→ZMod p) (x:ι→ZMod p):ZMod p:=
  ∑j,v j*L j x

theorem formMix (H:∀j,Form (L j)) (v:κ→ZMod p):Form (mix L v):=by
  intro x y t
  unfold mix
  rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by rw [H j x y t];ring

noncomputable def weight (v:κ→ZMod p):ℤ:=∏j,psi (v j)

noncomputable def flows (L:κ→(ι→ZMod p)→ZMod p):Finset (κ→ZMod p):=
  univ.filter (fun v=>constant (mix L v))

noncomputable def score (L:κ→(ι→ZMod p)→ZMod p):ℤ:=
  ∑v∈flows L,weight v*psi (mix L v 0)

variable [Fintype ι]

noncomputable def legal (L:κ→(ι→ZMod p)→ZMod p):Finset (ι→ZMod p):=
  univ.filter (fun x=>∀j,L j x≠0)

theorem primal :
    ∑x:ι→ZMod p,∑v:κ→ZMod p,weight v*psi (mix L v x)=
      ((legal L).card:ℤ)*((p:ℤ)^Fintype.card κ*(p-1)):=by
  have B (x:ι→ZMod p):∑v:κ→ZMod p,weight v*psi (mix L v x)=
      if ∀j,L j x≠0 then (p:ℤ)^Fintype.card κ*(p-1) else 0:=full (fun j=>L j x)
  simp only [B,←sum_filter,sum_const,nsmul_eq_mul,legal]

theorem secondary (H:∀j,Form (L j)):
    ∑v:κ→ZMod p,∑x:ι→ZMod p,weight v*psi (mix L v x)=
      (p:ℤ)^Fintype.card ι*score L:=by
  rw [score,flows,sum_filter,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [←mul_sum,dual (formMix H v)]
  split <;>ring

theorem formula (H:∀j,Form (L j)):
    ((legal L).card:ℤ)*((p:ℤ)^Fintype.card κ*(p-1))=
      (p:ℤ)^Fintype.card ι*score L:=by
  rw [←primal,sum_comm,secondary H]

theorem possible (H:∀j,Form (L j)):
    (∃x,∀j,L j x≠0) ↔ 0<score L:=by
  have P:0<(p:ℤ):=by exact_mod_cast (prime p).pos
  have Q:0<(p:ℤ)-1:=by have:=(prime p).one_lt;omega
  have B:((legal L).card:ℤ)>0 ↔ (∃x,∀j,L j x≠0):=by
    rw [gt_iff_lt,Int.natCast_pos,card_pos]
    simp [Finset.Nonempty,legal]
  rw [←B,gt_iff_lt,←mul_pos_iff_of_pos_right (show 0<(p:ℤ)^Fintype.card κ*(p-1) by positivity),
    formula H,mul_pos_iff_of_pos_left (by positivity)]

#print axioms formula
#print axioms possible

end Flow

end Repair

end Torus.Compression
