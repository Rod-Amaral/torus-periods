import TorusFiveInkBridge
import TorusFiveInkCases17
import TorusFiveInkCases19
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

variable [Fact p.Prime] {f g:ZMod p→ZMod p}

theorem mixed (hp:17≤p) (hp':p<23) {A B:ZMod p→Fin 2}
    (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g)) (ne:f≠g)
    (l:ClosedColors f g A B) (r:ClosedColors g f B A) :
    ∃ c:Fin 2,∀ t∈regular f g,A t=c ∧ B t=c := by
  by_cases e:∃ z, f z=g z
  · obtain ⟨a,b,h,s,t,⟨V⟩⟩:=viewpoint (by omega) hf hg e
    have d:=V.separate ne
    apply V.constant _ l r
    have prime:Nat.Prime p:=Fact.out
    have cases:p=17 ∨ p=19:=by interval_cases p <;> first | decide | contradiction
    rcases cases with rfl|rfl
    · exact verified17 a b h s t d
    exact verified19 a b h s t d
  push Not at e
  have E:regular f g=univ:=filter_true_of_mem (fun z _=>e z)
  apply Meld.threshold_rule (by omega) hf hg ne l r
  rw [E,card_univ,ZMod.card];omega

theorem sufficient (hp:17≤p) : Duo.Sufficient 2 p:=by
  by_cases big:23≤p
  · exact Meld.sufficient big
  exact ⟨by omega,fun hf hg ne l r=>mixed hp (by omega) hf hg ne l r⟩

#print axioms sufficient

end Torus.Mirror.Spin.Ink
