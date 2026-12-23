import TorusFiveArborUltraTouch
import TorusFiveArborPivotNetwork
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


open Torus.Compression Torus.Compression.Pivot
variable {p r s t m d h j D:ℕ} {f:ι→κ→Point} {z:ι→Point} {σ:ι→κ}


theorem bad_touch (L:0<t) :
    Bad p t z c = Touch p (t-1) (fun i=>(z i).1) (fun i=>(z i).2) (fun i=>c i+1) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨A,B⟩ l K Q
    have H:l<t:=by omega
    rcases le_total (c u) (c v) with T|T
    · rw [max_eq_right (Nat.add_le_add_right T 1),←Nat.add_assoc]
      exact of_not_not fun N=>B ⟨l,H,Q,N⟩
    rw [max_eq_left (Nat.add_le_add_right T 1),←Nat.add_assoc]
    exact of_not_not fun N=>A ⟨l,H,Q,N⟩
  intro H
  constructor
  · rintro ⟨l,K,Q,U⟩
    apply U
    rw [Nat.add_assoc]
    exact (pow_dvd_pow _ (Nat.add_le_add_left (le_max_left _ _) l)).trans (H l (by omega) Q)
  rintro ⟨l,K,Q,U⟩
  apply U
  rw [Nat.add_assoc]
  exact (pow_dvd_pow _ (Nat.add_le_add_left (le_max_right _ _) l)).trans (H l (by omega) Q)

theorem bad_perfect (L:0<t) : Perfect (Bad p t z c) E :=by
  rw [bad_touch L]
  exact touch_perfect _ _ _ _ _ _

theorem bad_selected :
    Clique (Opp (Bad p t z c)) S ↔ Selected p t (fun i:S=>z i) (fun i:S=>c i) :=by
  constructor
  · intro H i l N B
    by_contra G
    exact H _ i.2 _ l.2 (fun K=>N (Subtype.ext K)) ⟨fun T=>G (T.up B),G⟩
  intro H i I l J N U
  have B:(⟨i,I⟩:S)≠⟨l,J⟩:=ne_of_apply_ne Subtype.val N
  rcases le_total (c i) (c l) with D|D
  · exact U.2 (H _ _ B D)
  exact U.1 (H _ _ B.symm D).symm

end Threshold

end Torus.Decomposition
