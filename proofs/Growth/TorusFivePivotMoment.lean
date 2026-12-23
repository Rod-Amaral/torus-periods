import TorusFivePivotSpan
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Mirror.Spin Torus.Chord Polynomial
variable {D:Curve p}



theorem signed_sum (hp:2<p) (h:∀x∈S,Spin.delta D x≠0) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:S.card*(5*p)+2*(u*p)≤u*e^2) (pe:0<e) :
    -((S.card:ℤ)*e) ≤ ∑x∈S,balance S (disc D) m x := by
  let L:=balance S (disc D) m
  have bound:(∑x∈S,L x^2)≤(S.card:ℤ)*e^2:=by
    have total:=second_count hp h odd hu size
    have g:=wide
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>sq_nonneg _)).trans
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hu: (0:ℤ)<u)
    apply total.trans
    rw [mul_left_comm (↑u:ℤ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by positivity)
  have f:=sum_le_sum (s:=S) (fun x _=>(show -2*(e:ℤ)*L x≤L x^2+e^2 by
    nlinarith only [sq_nonneg (L x+(e:ℤ))]))
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at f
  change -((S.card:ℤ)*e) ≤ ∑x∈S,L x
  apply le_of_mul_le_mul_left _ (by positivity:(0:ℤ)<2*e)
  nlinarith only [f,bound]



theorem count_loss (g:Closed D S T) (hp:2<p) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:S.card*(5*p)+2*(u*p)≤u*e^2) (pe:0<e) :
    S.card*S.card+(∑v∈T,loss S (Spin.flip D v))≤T.card*S.card+(e+2)*S.card := by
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

theorem small_loss (g:Closed D S T) (hp:2<p) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:S.card*(5*p)+2*(u*p)≤u*e^2) (pe:0<e) (cmp:T.card≤S.card) (big:4*(e+2)≤S.card) :
    S.card≤2*(T.filter (fun v=>loss S (Spin.flip D v)≤4*(e+2))).card := by
  let U:=T.filter (fun v=>loss S (Spin.flip D v)≤4*(e+2))
  have b:=count_loss g hp odd hu size wide pe
  have sm:U⊆T:=filter_subset _ _
  have l:=sum_le_sum (s:=T \ U) (fun v h=>(show 4*(e+2)≤loss S (Spin.flip D v) from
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
#print axioms small_loss

end
end Torus.Mirror.Pivot
