import TorusFiveArborWMarks
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


open Fill
variable {f:ι→Point} {V:Finset ι}
theorem line_total (w:F→F→ℕ)
    (H:∀t c:F,scan w t c≤k) (size:mass w+d=p*k) (small:2*d<p):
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
  have R:=remove S G (fun y=>⟨x y,Nat.sub_self _⟩) small
  unfold l at R
  omega


theorem splitOne (A:Abundant p k d f V) (small:2*d<p):
    ∃v:F→ℕ,(∑y,v y)=k ∧ ∀y,Bound p (v y) f (row f V y):=by
  have H (t c:F):scan (mat p f V) t c≤k:=by
    have B:=A.1 t.val c.val
    rw [←rows_sum (p:=p) f] at B
    simp only [row_pick,entry,Int.cast_natCast,ZMod.natCast_zmod_val] at B
    exact B
  have J:=bound_sum (Fact.out (p:=p.Prime)).pos A.1
  have B:=A.2
  obtain ⟨v,U,X⟩:=line_total (d:=p*k-V.card) _ H (by rw [mat_mass];omega)
    ((Nat.mul_le_mul_left 2 (show p*k-V.card≤d by omega)).trans_lt small)
  refine ⟨v,U,fun y t c=>?_⟩
  rw [entry]
  exact X _ _


theorem shape_step (small:2*d<p) (hm:p≤m) (A:Abundant (p*m) k d f V)
    (ih:∀{g:ι→Point} {W:Finset ι},Abundant m k d g W → Shape p m k g W):
    Shape p (p*m) k f V:=by
  have P:0<p:=(Fact.out (p:=p.Prime)).pos
  have D:d<p:=by nlinarith
  have L (t c:ℤ):=Shape.lift t c (P.trans_le hm) A (ih (project_abundant (P.trans_le hm) A t c))
  have C:Shape p p (m*k) f V:=splitOne ⟨project_size (P.trans_le hm) A.1,by
    rw [←mul_assoc];exact A.2⟩ small
  obtain ⟨w,W,B,c,Q⟩:=C.block A D
  obtain ⟨v,E,U⟩:=L 0 c
  have K:∀y:F,w y=m*v y:=by
    have H (y:F) (_:y∈univ):w y≤m*v y:=by
      rw [←Q y]
      exact (U y).2.1
    have F₀:(∑y,w y)=∑y,m*v y:=by rw [←mul_sum,E,W]
    exact fun y=>(sum_eq_sum_iff_of_le H).mp F₀ _ (mem_univ y)
  refine ⟨v,E,fun y t b=>?_⟩
  obtain ⟨u,_,G⟩:=L t b
  apply (G y).1.trans
  have Z: m*u y≤m*v y+d:=by
    rw [←K]
    exact (G y).2.2.trans (Nat.add_le_add_right (B y t b) _)
  by_contra! h
  have T:=Nat.mul_le_mul_left m (show v y+1≤u y by omega)
  rw [mul_add,mul_one] at T
  omega

theorem shapePower (small:2*d<p) (H:Abundant (p^(a+1)) k d f V):
    Shape p (p^(a+1)) k f V:=by
  induction a generalizing f V with
  | zero=>
    rw [pow_one] at H ⊢
    exact splitOne H small
  | succ a ih=>
    rw [pow_succ'] at H ⊢
    exact shape_step small (Nat.le_self_pow (Nat.succ_ne_zero a) p) H (fun G=>ih G)

theorem repair_prime (D:2*d<p) (a:ℕ):Repairable (p^a) d:=by
  induction a with
  | zero=>rw [pow_zero];exact one d
  | succ a ih=>
    intro α k f V H L
    have hp:0<p:=(Fact.out (p:=p.Prime)).pos
    obtain ⟨v,E,W⟩:=(shapePower D H).range (Nat.pow_pos hp) H
    have R:∃y:ZMod p,(row f V y).card<p^(a+1)*v y:=by
      by_contra! R
      have K:=(sum_le_sum (s:=univ) (fun y _=>R y))
      rw [←mul_sum,E,rows_sum] at K
      exact L.not_ge K
    obtain ⟨y,J⟩:=R
    have A:Abundant (p^(a+1)) (v y) d f (row f V y):=⟨(W y).1,(W y).2.2⟩
    have C:∀i∈row f V y,(f i).2 ≡ y.val [ZMOD p]:=by
      intro i hi
      rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact (mem_filter.mp hi).2
    rw [pow_succ',mul_assoc] at J
    obtain ⟨x,X⟩:=missing (f:=f) hp J 0
    simp only [zero_mul,zero_add] at X
    obtain ⟨P,G⟩:=ih _ _ _ _ (zoom_abundant A C x) X
    refine ⟨rise p x y.val P,row_hole E (fun y=>(W y).1) (y:=y) ?_⟩
    rw [pow_succ']
    exact lift C G


end
end Torus.Projection.Energy.Wronski
