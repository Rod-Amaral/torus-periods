import TorusFiveArborRealStitch
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem Across.marked (hm:0<m) (R:Across m n k f V)
    (H:Abundant (m*n) k d f V):
    ∃W:Finset Point,W.card≤d ∧ Marked n (m*k) f V W := by
  let _:NeZero m:=⟨hm.ne'⟩
  let F:=fun c:ZMod m=>pick m (fun h=>0*h+c.val) f V
  have K (c:ZMod m):=R 0 c.val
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
  obtain ⟨i,I,B⟩:=(A c).2.short_iff.mp D
  exact ⟨_,mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem _ I⟩,B⟩

theorem join (hm:0<m) (hn:0<n) (co:m.Coprime n) (D:Room n d)
    (J:m*n*k≤V.card+d) (A:Across m n k f V) (B:Across n m k f V):
    FullCount (m*n) k f V:=by
  obtain ⟨W,K,F⟩:=A.marked hm (d:=d) ⟨A.bound hn co,J⟩
  apply stitch hm hn co A
  intro P H
  obtain ⟨x,y,L⟩:=F.focus hn D K H
  exact ⟨x,y,L,B _ _⟩

theorem iff_join (hm:0<m) (hn:0<n) (co:m.Coprime n) (D:Room n d)
    (J:m*n*k≤V.card+d):
    FullCount (m*n) k f V ↔ Across m n k f V ∧ Across n m k f V:=by
  refine ⟨fun K=>?_,fun K=>join hm hn co D J K.1 K.2⟩
  have S {m n:ℕ} (_hm:0<m) (hn:0<n) (co:m.Coprime n) (W:FullCount (m*n) k f V):
      Across m n k f V:=by
    obtain ⟨κ,g,U,_,L⟩:=W
    intro t c
    let _:NeZero n:=⟨hn.ne'⟩
    have H:=L.test.reduce co t c
    rw [joint] at H
    have T:Supplied n k f (pick m (fun h=>t*h+c) f V) g (pick m (fun h=>t*h+c) g U):=by
      intro x y
      have R:=H x y
      rwa [joint,card_disjSum] at R
    refine ⟨κ,g,_,?_,T⟩
    have B:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i (_:i∈(univ:Finset (ZMod n)))=>T 0 i.val)
    rw [sum_add_distrib,translate_sum _ _ (fun h=>0*h),translate_sum _ _ (fun h=>0*h),
      sum_const,card_univ,ZMod.card,smul_eq_mul] at B
    exact B
  exact ⟨S hm hn co K,S hn hm co.symm (by rwa [mul_comm n])⟩

end Genuine

end Torus.Projection.Energy.Fill
