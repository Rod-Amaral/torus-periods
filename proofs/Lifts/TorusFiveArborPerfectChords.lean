import TorusFiveArborPerfectCycle
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

namespace Five
variable {i l h:Fin 5} {B:Finset (Dir p)}


def base (p:ℕ) : Finset (Dir p) := {none,some 0,some 1}
def chords : Finset Point := {(1,2),(4,2),(3,2),(3,4)}

theorem steps : ∀i l:Fin 5,i≠l → dx i l ∣ 24 ∨ dy i l ∣ 24 :=by decide
theorem four : ∀i l:Fin 5,¬edge i l →
    (dx i l,dy i l)∈chords ∨ (-dx i l,-dy i l)∈chords :=by decide
theorem good : ∀w∈chords,w.1∣24 ∧ w.2∣24 ∧ (w.2-w.1)∣24 :=by decide

theorem nz (P:5≤p) {x:ℤ} (X:x∣24) : (x:ZMod p)≠0 :=
  fun K=>avoids P (((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp K).trans X)

theorem low (p:ℕ) (u:Fin 5) : digit p point 0 u =
    (((point u).1:ZMod p),((point u).2:ZMod p)) :=by simp [digit,look]

theorem separated (P:5≤p) (N:i≠l) : digit p point 0 i≠digit p point 0 l :=by
  intro K
  rw [low,low,Prod.mk.injEq] at K
  rcases steps i l N with L|L
  · exact nz P L (by rw [dx,Int.cast_sub,K.1,sub_self])
  exact nz P L (by rw [dy,Int.cast_sub,K.2,sub_self])

theorem member (p:ℕ) (A:edge i l):
    Shares (axisMap p) (base p) (digit p point 0 i) (digit p point 0 l) := by
  rw [low,low]
  rcases A with X|Y|Z
  · refine ⟨none,by simp [base],?_⟩
    simp [axisMap,sub_eq_zero.mp X]
  · refine ⟨some 0,by simp [base],?_⟩
    simp [axisMap,sub_eq_zero.mp Y]
  refine ⟨some 1,by simp [base],?_⟩
  have K:=congrArg (fun x:ℤ=>(x:ZMod p)) Z
  simp only [dx,dy,Int.cast_sub] at K
  simp only [axisMap,one_mul,Prod.mk.injEq,and_true]
  linear_combination -K

def lineOf (p:ℕ) [Fact p.Prime] (w:Point):Dir p := some ((w.2:ZMod p)/(w.1:ZMod p))
def blockedSet (p:ℕ) [Fact p.Prime] := chords.image (lineOf p)

theorem good_small (P:5≤p) {w:Point} (W:w∈chords) : lineOf p w∉base p :=by
  obtain ⟨x,y,z⟩:=good w W
  have L:=nz P z
  rw [Int.cast_sub] at L
  simp [lineOf,base,div_ne_zero (nz P y) (nz P x),div_eq_iff (nz P x),sub_ne_zero.mp L]

end Five

end Torus.Decomposition
