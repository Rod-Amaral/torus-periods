import TorusFiveSpinLines
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

theorem Closed.economy (g:Closed D S T) (hp:2<p) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:5*p^2+2*u*p≤u*e^2) (pe:0<e) :
    S.card*S.card+(∑v∈T,loss S (flip D v))≤T.card*S.card+(e+2)*S.card := by
  have b:=signed_sum hp g.left odd hu size wide pe
  have z (x:F) (hx:x∈S) :
      (S.card:ℤ)+balance S (disc D) m x ≤ (∑t∈S,((secants D T t x).card:ℤ))+2 := by
    have :=sum_le_sum (s:=S) (fun t ht=>g.lower hp odd ht hx)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_ite_eq',
      ite_eq_left hx] at this
    exact this
  have h:=sum_le_sum z
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have y:=g.upper
  zify at y ⊢
  nlinarith only [b,h,y]

theorem Closed.most (g:Closed D S T) (hp:2<p) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:5*p^2+2*u*p≤u*e^2) (pe:0<e) (cmp:T.card≤S.card) (big:4*(e+2)≤S.card) :
    S.card≤2*(T.filter (fun v=>loss S (flip D v)≤4*(e+2))).card := by
  let U:=T.filter (fun v=>loss S (flip D v)≤4*(e+2))
  have b:=g.economy hp odd hu size wide pe
  have sm:U⊆T:=filter_subset _ _
  have l:=sum_le_sum (s:=T \ U) (fun v h=>(show 4*(e+2)≤loss S (flip D v) from
    (lt_of_not_ge (fun e=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩))).le))
  have y:=l.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sm] at y
  rw [Nat.sub_mul] at y
  have w:=Nat.mul_le_mul_right (4*(e+2)) (card_le_card sm)
  change S.card≤2*U.card
  by_contra! h
  have v:=(Nat.mul_le_mul_right (S.card-4*(e+2)) cmp)
  rw [Nat.mul_sub,Nat.mul_sub] at v
  have q:=Nat.mul_le_mul_left S.card big
  have r:=Nat.mul_le_mul_left T.card big
  nlinarith only [y,b,Nat.sub_add_cancel w,Nat.sub_add_cancel q,Nat.sub_add_cancel r,v,
    Nat.mul_lt_mul_of_pos_left h (by omega:0<e+2)]
#print axioms Closed.most
end
end Torus.Mirror.Spin
