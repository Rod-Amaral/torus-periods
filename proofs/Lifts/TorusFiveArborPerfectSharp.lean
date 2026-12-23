import TorusFiveArborPerfectBan
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

namespace Five
variable {i l h:Fin 5} {B:Finset (Dir p)}


def relation (p m:ℕ) (D:Finset (Dir p)) :=
  links p (m+1) point (fun _ _=>D)

theorem atZero (P:5≤p) (N:i≠l) :
    relation p m B i l ↔ Shares (axisMap p) B (digit p point 0 i) (digit p point 0 l) :=
  atDigit (Nat.succ_pos m) (by simp [same]) (separated P N)

theorem counterexample (P:5≤p) (L:3≤k) (U:k+3≤p+1) (m:ℕ) :
    ∃D:Finset (Dir p), D.card=k ∧ Fails (relation p m D) := by
  by_cases K:2*k≤p+1
  · obtain ⟨D,X,Y,Z⟩:=grow P L K
    exact ⟨D,Z,failure (Or.inl (fun _ _ N=>(atZero P N).trans (form P X Y N)))⟩
  obtain ⟨D,X,Y,Z⟩:=grow P (show 3≤p+1-k by omega) (by omega)
  refine ⟨univ \ D,?_,failure (Or.inr ?_)⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Z]
    unfold Dir
    rw [Fintype.card_option,ZMod.card]
    omega
  intro i l N
  exact (not_congr (atZero P N)).trans
    ((flip_axis D (separated P N)).symm.trans (form P X Y N))

def Guarantee (p m k:ℕ) :=
  ∀(ι:Type) (f:ι→Point), Cap (p^(m+1)) (p^(m+1)) f →
    ∀D:Finset (Dir p), D.card=k → ∀E:Finset ι,∀w:ι→ℕ,∀n,
      Layers (links p (m+1) f (fun _ _=>D)) E w n ↔ Bound (links p (m+1) f (fun _ _=>D)) E w n

theorem classification (p:ℕ) [Fact p.Prime] (m k:ℕ) :
    Guarantee p m k ↔ k≤2 ∨ p+1≤k+2 := by
  constructor
  · intro G
    by_contra! R
    have P:5≤p:=by omega
    obtain ⟨D,C,H,N⟩:=counterexample P (by omega:3≤k) (by omega) m
    exact N ((G _ point (cap P m) D C univ (fun _=>1) 2).mpr H)
  intro A ι f _ D C E w n
  apply (fixed _ f _ E).iff
  rw [Allowed,card_sdiff_of_subset (subset_univ _),card_univ,C]
  unfold Dir
  rw [Fintype.card_option,ZMod.card]
  omega

end Five

end Torus.Decomposition
