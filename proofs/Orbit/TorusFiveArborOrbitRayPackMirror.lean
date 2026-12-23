import TorusFiveArborOrbitRayPackTone
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem own_place (I:owns x i.1):
    (∃f:Fin c,∃d:ZMod q,Fill.site (view x i)=.inside f d) ∨
    (∃f:Fin c,Fill.site (view x i)=.outside (.bar f)):=by
  rcases i with ⟨t,z,w⟩
  rcases I with ⟨f,H|H⟩
  · change t=.main (f,x) at H
    subst t
    left
    exact ⟨f,(if turn x z=0 ∧ live w then 1 else 0),by simp [view,send,Fill.site]⟩
  change t=.bar (f,x) at H
  subst t
  by_cases D:x=z
  · exact .inr ⟨f,by simp [view,send,Fill.site,turn,D]⟩
  exact .inl ⟨f,1,by simp [view,send,Fill.site,turn,D]⟩

theorem own_tone (I:owns x i.1):
    (∃f:Fin c,∃d:C q,Fill.tone (view x i)=.focus f d) ∨
    (∃f:Fin c,∃d:Quiet q,Fill.tone (view x i)=.calm f d):=by
  rcases i with ⟨t,z,w⟩
  rcases I with ⟨f,H|H⟩
  · change t=.main (f,x) at H
    subst t
    by_cases D:live w
    · exact .inl ⟨f,(if turn x z=0 then mark w else 0),by simp [view,send,Fill.tone,D]⟩
    exact .inr ⟨f,low w D,by simp [view,send,Fill.tone,D]⟩
  change t=.bar (f,x) at H
  subst t
  left
  exact ⟨f,(if turn x z=0 then fixed q else colour w),by simp [view,send,Fill.tone]⟩

theorem site_owner (I:owns x i.1):
    Fill.site (view x i)=Fill.site (view x j) ↔ site i=site j:=by
  conv_lhs=>rw [eq_comm]
  conv_rhs=>rw [eq_comm]
  rcases own_place I with ⟨f,d,H⟩|⟨f,H⟩
  · rw [H,(inward ..).mp H,inward]
  rw [H,(outward ..).mp H,outward]

theorem tone_owner (I:owns x i.1):
    Fill.tone (view x i)=Fill.tone (view x j) ↔ tone i=tone j:=by
  conv_lhs=>rw [eq_comm]
  conv_rhs=>rw [eq_comm]
  rcases own_tone I with ⟨f,d,H⟩|⟨f,d,H⟩
  · rw [H,(focus_view ..).mp H,focus_view]
  rw [H,(calm_view ..).mp H,calm_view]

theorem site_corr (I:owns x i.1 ∨ owns x j.1):
    Fill.site (view x i)=Fill.site (view x j) ↔ site i=site j:=by
  rcases I with I|I
  · exact site_owner I
  conv_lhs=>rw [eq_comm]
  conv_rhs=>rw [eq_comm]
  exact site_owner I

theorem tone_corr (I:owns x i.1 ∨ owns x j.1):
    Fill.tone (view x i)=Fill.tone (view x j) ↔ tone i=tone j:=by
  rcases I with I|I
  · exact tone_owner I
  conv_lhs=>rw [eq_comm]
  conv_rhs=>rw [eq_comm]
  exact tone_owner I

end Torus.Duplex.Pack
