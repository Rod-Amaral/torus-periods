import TorusFiveBinaryParam

/-! Moving the origin of the parameter preserves the standard parabola. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ} {S : Finset (XY p)} {O : XY p} {F : Frame p}
  {C E : ZMod p → V p}

def shift (r : ZMod p) (x : V p) : V p :=
  (x.1,x.2.1-r*x.1,x.2.2-2*r*x.2.1+r^2*x.1)

theorem Spans.shifted (h : Spans F) (r : ZMod p) : Spans (shift r ∘ F) := by
  intro f hf
  obtain ⟨⟨a,b,c⟩,e⟩ := h f hf
  refine ⟨(a+b*r+c*r^2,b+2*c*r,c),fun x => ?_⟩
  rw [e]
  simp only [Function.comp_apply,dot,shift]
  ring

theorem shift_scale (r d : ZMod p) (x : V p) :
    shift r (sm d x) = sm d (shift r x) := by
  unfold shift sm
  simp only [Prod.mk.injEq]; exact ⟨trivial,by ring,by ring⟩

variable [Fact p.Prime]

theorem Trace.move (T : Trace S O F C) {v u r : ZMod p} (hu : u ≠ 0)
    (h : ∀ t, Ray (shift r (C (v+u*t))) (E t)) :
    Nonempty (Trace S O (shift r ∘ F) E) := by
  refine ⟨⟨fun t => T.pt (v+u*t),fun _ => T.mem _,fun _ => T.away _,?_,?_⟩⟩
  · intro x hx ne
    obtain ⟨s,e⟩ := T.cover _ hx ne
    exact ⟨(s-v)/u,by rw [mul_div_cancel₀ _ hu,add_sub_cancel,e]⟩
  · intro t
    obtain ⟨d,hd,eq⟩ := T.rep (v+u*t)
    apply Ray.chain _ (h t)
    exact ⟨d,hd,by rw [Function.comp_apply,eq,shift_scale]⟩

theorem Trace.move_mono (T : Trace S O F mono) (r : ZMod p) :
    Nonempty (Trace S O (shift r ∘ F) mono) := by
  apply T.move (v:=r) (u:=1) one_ne_zero
  intro t
  exact ⟨1,one_ne_zero,by unfold shift mono sm; simp only [Prod.mk.injEq]; exact ⟨by ring,by ring,by ring⟩⟩

#print axioms Trace.move
end Torus.BinaryCases.Geo
