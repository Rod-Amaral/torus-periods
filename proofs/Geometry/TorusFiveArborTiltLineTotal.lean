import TorusFiveArborTiltExcess
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

theorem line_total (w:F→F→ℕ)
    (H:∀t c:F,scan w t c≤k) (size:mass w+d=p*k) (small:d*d<p):
    ∃v:F→ℕ,(∑y,v y)=k ∧ ∀y x,w y x≤v y:=by
  have J (y:F):∃x,∀c,w y c≤w y x:=by
    obtain ⟨x,_,h⟩:=exists_max_image univ (w y) univ_nonempty
    exact ⟨x,fun c=>h _ (mem_univ c)⟩
  choose x X using J
  let v (y:F):=w y (x y)
  let e (y c:F):=v y-w y c
  let g (t c:F):=k-scan w t c
  have U (t c:F):scan e t c + scan w t c = ∑y,v y:=by
    rw [scan,scan,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    exact Nat.sub_add_cancel (X y _)
  have V (t c:F):g t c+scan w t c=k:=Nat.sub_add_cancel (H t c)
  have G (t:F):∑c,g t c=d:=by
    have T:(∑c,g t c)+(∑c,scan w t c)=∑_c:F,k:=by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun c _=>V t c
    rw [scan_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at T
    omega
  refine ⟨v,?_,X⟩
  by_contra ne
  have K:k<∑y,v y:=by
    by_contra! L
    have A:mass w≤p*∑y,v y:=by
      rw [←scan_sum w 0]
      calc
        _ ≤ ∑_c:F,∑y,v y:=sum_le_sum fun c _=>by have:=U 0 c;omega
        _ = _:=by simp [ZMod.card]
    have Q:=Nat.mul_le_mul_left p (show (∑y,v y)+1≤k by omega)
    rw [mul_add,mul_one] at Q
    have:d<p:=by nlinarith
    omega
  let l:=(∑y,v y)-k
  have S (t c:F):scan e t c=l+g t c:=by
    have:=U t c
    have:=V t c
    unfold l
    omega
  have R:=removeExcess S G (fun y=>⟨x y,Nat.sub_self _⟩) small
  unfold l at R
  omega

#print axioms line_total

end Energy

end Torus.Projection
