import TorusFiveArborPerfectFree
import TorusFiveArborPivotDet
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

namespace Five
variable {i l h:Fin 5} {B:Finset (Dir p)}


def point : Fin 5→Point
  | 0=>(0,0)
  | 1=>(1,0)
  | 2=>(1,2)
  | 3=>(4,2)
  | 4=>(4,4)

def dx (i l:Fin 5):ℤ := (point l).1-(point i).1
def dy (i l:Fin 5):ℤ := (point l).2-(point i).2

def edge (i l:Fin 5) :Prop:=dx i l=0 ∨ dy i l=0 ∨ dy i l=dx i l

instance (i l:Fin 5):Decidable (edge i l):=by unfold edge;infer_instance

theorem numerical : ∀u:Fin 25, 5≤u.val → u.val.Prime → ¬u.val∣24:=by decide

theorem avoids (P:5≤p) : ¬(p:ℤ)∣24:=by
  intro K
  have E:p∣24:=by exact_mod_cast K
  have LT:=Nat.le_of_dvd (by decide:0<24) E
  exact numerical ⟨p,by omega⟩ P Fact.out E

theorem volume :
    ∀i l h:Fin 5,i≠l → i≠h → l≠h → dx i l*dy i h-dx i h*dy i l∣24:=by decide

theorem cap (P:5≤p) (m:ℕ) : Cap (p^(m+1)) (p^(m+1)) point := by
  intro i l h I J K L
  have E:(p:ℤ)∣((p^(m+1):ℕ):ℤ):=by
    rw [Int.natCast_pow,pow_succ']
    exact dvd_mul_right _ _
  have B:=Torus.Compression.Pivot.Rows.Sample.determinant L (p:ℤ) (dvd_mul_of_dvd_left E _)
    (dvd_mul_of_dvd_left E _) (dvd_mul_of_dvd_left E _) (dvd_mul_of_dvd_left E _)
    (dvd_mul_of_dvd_left E _)
  exact avoids P (B.trans (volume i l h I J K))

theorem cycle :
    ∀i l h:Fin 5,i≠l → i≠h → l≠h →
      ¬(edge i l ∧ edge i h ∧ edge l h) ∧ ¬(¬edge i l ∧ ¬edge i h ∧ ¬edge l h):=by decide

end Five

end Torus.Decomposition
