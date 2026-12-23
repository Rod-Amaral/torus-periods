import TorusFiveArborFringeUnique
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

noncomputable def mass (a:ℕ):ℕ→(ℕ→F)→ℕ
  | 0,f=>if Moves 3 (a+2) f then 1 else 0
  | t+1,f=>∑i:F,mass a t (f ∘ put i)

theorem low (f:ℕ→F) (a t:ℕ):mass a t f≤3^t:=by
  induction t generalizing f with
  | zero=>rw [mass];split <;>simp
  | succ t ih=>
    rw [mass]
    apply (sum_le_sum (s:=univ) (fun i _=>ih (f ∘ put i))).trans
    simp [ZMod.card,pow_succ']

theorem absent (M:Solid 3 (a+t+2) f A):mass a t f=0:=by
  induction t generalizing f with
  | zero=>
    rw [mass,ite_eq_right]
    rintro ⟨x,X,y,Y,N⟩
    exact N ((M _ X).trans (M _ Y).symm)
  | succ t ih=>
    rw [mass]
    exact sum_eq_zero fun i _=>ih (fun x X=>M _ (put_lt i X))

theorem measure (H:Lip 3 z) (T:Tint 3 (a+t+2) t z f)
    (R:U⊆range (3^t)) (V:∀u∈U,splitAt 3 (a+t+2) t z u):U.card≤mass a t f:=by
  induction t generalizing U f z with
  | zero=>
    rw [mass]
    rcases U.eq_empty_or_nonempty with M|⟨u,M⟩
    · simp [M]
    obtain ⟨y,Y,_,N⟩:=V u M
    have X:u<3^(a+0+2):=(mem_range.mp (R M)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [ite_eq_left (show Moves 3 (a+2) f from ⟨u,X,y,Y,fun L=>N ((T.diff X Y).mp L)⟩)]
    exact (card_le_card R).trans (by simp)
  | succ t ih=>
    rw [split_count R,mass]
    apply sum_le_sum
    intro i _
    apply ih (H.sub i) (T.down ‹Lip 3 z› i) (filter_subset _ _)
    intro u L
    obtain ⟨x,X,G,N⟩:=V _ (mem_filter.mp L).2
    obtain ⟨l,y,Y,rfl⟩:=breakdown X
    have I:=put_first G
    subst l
    refine ⟨y,Y,(put_same _ _ _ _).mp G,fun J=>N ?_⟩
    rw [dy ‹Lip 3 z›,pow_succ']
    exact mul_dvd_mul_left _ J

end Torus.Pencil.Arbor.Depth.Fringe
