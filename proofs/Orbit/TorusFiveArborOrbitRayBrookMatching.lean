import TorusFiveArborOrbitRayBrookAbel
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


theorem unique_other (N:f≠1) (E:act f p=p)
    (R:r≠p) (S:s≠p) (U:act f r=r) (V:act f s=s):r=s:=by
  obtain ⟨g,A,C⟩:=orient R.symm
  have H:fixes (conj g f):=by
    unfold fixes
    rw [←A,conj_act,E]
  have J:act (conj g f) (some 0)=some 0:=by rw [←C,conj_act,U]
  have K:act (conj g f) (act g s)=act g s:=by rw [conj_act,V]
  cases D:act g s with
  | none=>exact False.elim (S (inj g (D.trans A.symm)))
  | some x=>
    by_cases G:x=0
    · exact inj g (by rw [C,D,G])
    rw [D,H.eval,Option.some.injEq] at K
    rw [H.eval,Option.some.injEq,mul_zero,zero_add] at J
    rw [J,add_zero] at K
    have Q:Rivulet.slope (conj g f)=1:=mul_right_cancel₀ G (K.trans (one_mul _).symm)
    have W:=H.trn Q
    rw [J,trn_zero] at W
    exact False.elim (N (conj_inj g (W.trans (by simp [conj]))))

theorem Strong.common (L:Strong B K) (p:Pt q):
    ∃r:Pt q,r≠p ∧ ∀g∈B^6,act g p=p→act g r=r:=by
  obtain ⟨f,A⟩:=reaches p
  obtain ⟨x,C⟩:=(L.recenter f).finite_fixed
  refine ⟨act f⁻¹ (some x),?_,?_⟩
  · intro E
    have W:=congrArg (act f) E
    rw [cancel',A] at W
    contradiction
  intro g G H
  have U:conj f g∈(moved B f)^6:=by rw [moved_pow];exact mem_image_of_mem _ G
  have V:fixes (conj f g):=by unfold fixes;rw [←A,conj_act,H]
  apply inj f
  rw [cancel']
  exact C _ U V

def respects (B:Finset (G q)) (w:Pt q→Pt q):Prop:=
  (∀p,w p≠p) ∧ (∀p,w (w p)=p) ∧
  ∀g∈B^2,∀p,act g (w p)=w (act g p)

set_option maxHeartbeats 600000 in
theorem Strong.matching (L:Strong B K):∃w:Pt q→Pt q,respects B w:=by
  choose w W E using L.common
  have H (p:Pt q):∃g∈B^2,g≠1 ∧ act g p=p:=by
    obtain ⟨g,J,N⟩:=exists_mem_ne (L.large p) 1
    obtain ⟨A,C⟩:=mem_filter.mp J
    exact ⟨g,A,N,C⟩
  refine ⟨w,W,?_,?_⟩
  · intro p
    obtain ⟨g,I,N,A⟩:=H p
    have G:=L.lift (m:=2) (n:=6) I (by decide)
    have C:=E p g G A
    exact unique_other N C (W (w p)) (W p).symm (E _ g G C) A
  intro g G p
  obtain ⟨f,I,N,A⟩:=H p
  have C:=E p f (L.lift (m:=2) (n:=6) I (by decide)) A
  have U:conj g f≠1:=fun e=>N (conj_inj g (e.trans (by simp [conj])))
  have D:act (conj g f) (act g p)=act g p:=by rw [conj_act,A]
  exact unique_other U D ((inj g).ne (W p)) (W _)
    (by rw [conj_act,C]) (E _ _ (L.conjugate (m:=2) (n:=2) G I) D)

end
end Torus.Duplex.Ridge.Brook
