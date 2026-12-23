import TorusFiveArborOrbitRayPackMirror
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


theorem own_diff (I:owns x i.1):Fill.site (view x i)≠.outside (.solid 0):=by
  rcases own_place I with ⟨_,_,H⟩|⟨_,H⟩ <;> rw [H] <;> simp

theorem normal_value (N:Fill.site (view x i)≠.outside (.solid 0)):
    Fill.value (view x i)=value i:=by
  rcases i with ⟨t,z,w⟩
  cases t with
  | solid l | free l | rest=>rfl
  | bar e=>by_cases H:x=e.2 <;> simp [view,send,Fill.value,value,H]
  | main e=>
    by_cases H:x=e.2
    · exact own_value (i:=(.main e,z,w)) ⟨e.1,.inl (by simp [H])⟩
    simp [view,send,Fill.site,H] at N

theorem Guard.convert (L:Guard i j k)
    (I:owns x i.1 ∨ owns x j.1) (J:owns x i.1 ∨ owns x k.1):
    Fill.Guard (view x i) (view x j) (view x k):=by
  constructor
  · rcases I with I|I
    · exact own_ne I L.ne
    exact (own_ne I L.ne.symm).symm
  · intro H D
    exact (site_corr J).mpr (L.slot ((site_corr I).mp H) D)
  · intro e H K D
    exact (area_view ..).mpr (L.stem _ ((area_view ..).mp H) ((area_view ..).mp K) D)
  · intro H K
    have N:Fill.site (view x i)≠.outside (.solid 0):=by
      rcases I with I|I
      · exact own_diff I
      rw [H]
      exact own_diff I
    rw [normal_value N,normal_value (show Fill.site (view x j)≠.outside (.solid 0) by rw [←H];exact N),
      normal_value (show Fill.site (view x k)≠.outside (.solid 0) by rw [←K];exact N)]
    exact L.fine ((site_corr I).mp H) ((site_corr J).mp K)
  · intro D H
    exact (tone_corr J).mpr (L.mono (mt turn_eq.mpr D) ((tone_corr I).mp H))
  · intro e a b D E H K
    obtain ⟨z,V,Q⟩:=L.align (e,x) a b (mt turn_eq.mpr D) (turn_eq.mp E)
      ((focus_view ..).mp H) ((focus_view ..).mp K)
    exact ⟨z,(focus_view ..).mpr V,Q⟩
  intro E D A B
  exact L.spin (turn_eq.mp E) (mt turn_eq.mpr D) (shade_view x _ _ A) (shade_view x _ _ B)

theorem Game.owned (L:Game i j k) (I:owns x i.1) (J:owns x j.1):i.1≠j.1:=by
  have B:Fill.Game (view x i) (view x j) (view x k):=
    ⟨L.toGuard.convert (.inl I) (.inl I),L.g₁.convert (.inl J) (.inl J),
      L.g₂.convert (.inr I) (.inr J),L.g₃.convert (.inl J) (.inl J),
      L.g₄.convert (.inl I) (.inl I),L.g₅.convert (.inr J) (.inr I)⟩
  exact fun E=>B.clear (congrArg (send x) E)

end Torus.Duplex.Pack
