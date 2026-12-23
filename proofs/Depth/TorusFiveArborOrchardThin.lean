import TorusFiveArborBeaconCost
import TorusFiveShadeNear
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan


structure ThinAt (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A r:ZMod p):Prop where
  agree: PartialPrefix p (a+1) d z f A
  small: ∀x<p^(a+1),f x=A → 2*p*load (a+1) d r z x≤p^a

theorem ThinAt.solid (U:ThinAt p a d z f A r) (E:Barren p D k a n z) (N:r≠0)
    (J:d<D) (O:∀j,d<j → j<D → RoomAt p a j z f A)
    (S:Solid p (a+1) f A):False:=by
  have P:Prefix p (a+1) d z:=fun _ X _ Y=>U.agree _ X (S _ X) _ Y (S _ Y)
  apply E.reject (t:=d) (k:=D-(d+1)) (by omega) P N
  · apply P.gap E.good.lip
    intro x X
    have B:=U.small x X (S x X)
    rw [mul_comm 2 p,mul_assoc] at B
    by_contra! L
    have M:=Nat.mul_le_mul_left p L
    have G:=Nat.mul_lt_mul_of_pos_right (prime p).one_lt (Nat.pow_pos (prime p).pos (n:=a))
    omega
  intro b B
  exact (O (d+1+b) (by omega) (by omega)).fill S

theorem ThinAt.down (U:ThinAt p (a+1) d z f A r) (L:Lip p z)
    (many:∀i:F,Majority p (a+1) (f ∘ put i) A) (i:F):
    ThinAt p a d (child z i) (f ∘ put i) A r:=by
  refine ⟨U.agree.step L many U.small i,?_⟩
  intro x X V
  have K:=U.small _ (put_lt i X) V
  rw [load_step L,mul_add,mul_left_comm (2*p) p,pow_succ' p a] at K
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans K) (prime p).pos

theorem zero_solid (H:Lip p z) (T:Tint p (a+2) 0 z f) (M:∀i:F,Majority p (a+1) (f ∘ put i) A):
    Solid p (a+2) f A:=by
  intro x X
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨y,Y,N⟩:=(M i).present
  refine Eq.trans ((T.diff (put_lt i U) (put_lt i Y)).mpr ?_) N
  apply H
  rw [pow_one,dx]
  exact dvd_mul_right _ _

theorem ThinAt.reject (E:Barren p D t a n z)
    (T:Tint p (a+1) t z f) (K:Canopy p A (a+1) f)
    (O:OpenLevels p a t D z f A) (U:ThinAt p a d z f A r)
    (N:r≠0) (J:t<d) (W:d<D):False:=by
  induction a generalizing n t f z with
  | zero=>
    cases K with
    | base S=>exact U.solid E N W (fun j L=>O j (by omega)) S
  | succ a ih=>
    cases K with
    | base S=>exact U.solid E N W (fun j L=>O j (by omega)) S
    | step many i recu=>
      cases t with
      | zero=>exact U.solid E N W (fun j L=>O j (by omega)) (zero_solid E.good.lip T many)
      | succ t=>
        have G:=(index_le p (show 0<a+2 by omega)).trans (E.good.index_le (by omega))
        obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
        by_cases V:Beyond p (a+1) f i A
        · exact ih (E.down i) (T.down E.good.lip i) recu (O.step E.good T V)
            (U.down E.good.lip many i) (by omega)
        unfold Beyond at V
        push Not at V
        exact (U.down E.good.lip many (i+1)).solid (E.down _) N W
          (fun j L B=>(O j (by omega) B).down E.good.lip _) (V _ (by simp))
end Torus.Pencil.Arbor.Depth
