import TorusFiveArborFillFixed
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Marked (n k:ℕ) (f:ι→Point) (V:Finset ι) (W:Finset Point) :=
  ∀x y:ℤ, (pick n (fun h=>x*h+y) f V).card<k → ∃Q∈W,Pass n x y Q

theorem Works.marked (hm:0<m) (hn:0<n) (co:m.Coprime n) (R:Works n k d)
    (H:Abundant (m*n) k d f V):
    ∃W:Finset Point,W.card≤d ∧ Marked n (m*k) f V W := by
  let _:NeZero m:=⟨hm.ne'⟩
  let F:=fun c:ZMod m=>pick m (fun h=>0*h+c.val) f V
  have K (c:ZMod m):=R.finish hn (H.reduce hm hn co 0 c.val)
  choose α g U A using K
  let W:=univ.biUnion (fun c=>(U c).image (g c))
  have C:V.card+(∑c,(U c).card)=m*(n*k):=by
    have B:=sum_congr (s₁:=univ) (f:=fun c=>(F c).card+(U c).card)
      (g:=fun _=>n*k) rfl (fun c _=>(A c).1)
    rw [sum_add_distrib,show ∑c,(F c).card=V.card from translate_sum f V (fun h=>0*h),
      sum_const,card_univ,ZMod.card,smul_eq_mul] at B
    exact B
  have G:=H.2
  rw [mul_assoc] at G
  have I:W.card≤∑c,(U c).card:=card_biUnion_le.trans
    (sum_le_sum fun _ _=>card_image_le)
  refine ⟨W,by omega,?_⟩
  intro x y J
  have D:∃c:ZMod m,(pick n (fun h=>x*h+y) f (F c)).card<k:=by
    by_contra! L
    have Z:=sum_le_sum (s:=univ) (fun c _=>L c)
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at Z
    unfold F at Z
    simp_rw [pick_comm (m:=n) (n:=m)] at Z
    rw [translate_sum f _ (fun h=>0*h)] at Z
    exact J.not_ge Z
  obtain ⟨c,D⟩:=D
  obtain ⟨i,I,B⟩:=(A c).2.2.short_iff.mp D
  exact ⟨_,mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem _ I⟩,B⟩

theorem Marked.locate (A:Marked n k f V W) (hn:0<n) (D:Room n d)
    (C:W.card≤d) (H:Hole n k f V P):∃Q∈W,Same n P Q :=by
  obtain ⟨x,y,L,T⟩:=isolate hn D C id P
  obtain ⟨Q,I,B⟩:=A _ _ (H _ _ L)
  exact ⟨Q,I,T Q I B⟩

theorem Marked.focus (A:Marked n k f V W) (hn:0<n) (D:Room n d)
    (C:W.card≤d) (H:Hole n k f V P):∃x y,Focus n k f V P x y := by
  obtain ⟨x,y,L,T⟩:=isolate hn D C id P
  refine ⟨x,y,H,L,?_⟩
  intro Q J B
  obtain ⟨Q',I,U⟩:=A.locate hn D C J
  exact (T Q' I (B.move U)).trans U.symm

end Torus.Projection.Energy.Fill
