import TorusFiveArborLensForbid
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem clash (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A) (H:d<D) (P:0<t)
    (X:x<3^(k+t+1)) (C:f x=A) (V:v<3^(k+t+1)) (I:f v=A)
    (E:Exact 3 t ((v:ℤ)-x))
    (Y:y<3^(k+t+1)) (N:¬(3:ℤ)∣(y:ℤ)-x)
    (R:(q:F)≠0) (B₁:Exact 3 t ((q':ℤ)-q))
    (U:Wide (k+t+1) d q t z x) (U':Wide (k+t+1) d q' t z x)
    (K:fits 3 t d q ((y:ℤ)-x) (z y-z x)):False:=by
  have W:(3:ℤ)^(t+1+d)∣z v-z x:=
    (pow_dvd_pow _ (by omega:t+1+d≤t+D)).trans
      (row_gain L G X V C I P (by omega) E.1)
  have Z:Exact 3 t (((y:ℤ)-v)-(y-x)):=by
    rw [sub_sub_sub_cancel_left,←neg_sub,Exact,dvd_neg,dvd_neg]
    exact E
  have M:¬(3:ℤ)∣(y:ℤ)-v:=by
    intro J
    have :=dvd_add J ((dvd_pow_self _ P.ne').trans E.1)
    rw [sub_add_sub_cancel] at this
    exact N this
  have change (h:ℕ) (Q:fits 3 (t+1) d h ((y:ℤ)-v) (z y-z x)):
      fits 3 (t+1) d h ((y:ℤ)-v) (z y-z v):=by
    have B₂:z x≡z v [ZMOD (3:ℤ)^(t+1+d)]:=Int.modEq_iff_dvd.mpr W
    exact ((Int.ModEq.refl (z y)).sub B₂.symm).trans Q
  rcases options R P B₁ N Z K with O|O|O|O
  · exact forbidden L T G H X C Y N (U x (by simp) (by simp)) O
  · exact forbidden L T G H X C Y N (U' x (by simp) (by simp)) O
  · exact forbidden L T G H V I Y M (U v E.1 W) (change _ O)
  exact forbidden L T G H V I Y M (U' v E.1 W) (change _ O)

theorem lift_to (L:Lip 3 z) (S:Woven k A B t f)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A)
    (R:(q:F)≠0) (H:d<D) (P:0<t)
    (Y:y<3^(k+t+1)) (E:f y=A) (N:¬(3:ℤ)∣(y:ℤ)-x)
    (M:fits 3 1 d q ((y:ℤ)-x) (z y-z x)):
    ∃v<3^(k+t+1),f v=A ∧ ¬(3:ℤ)∣(v:ℤ)-x ∧ fits 3 t d q ((v:ℤ)-x) (z v-z x):=by
  suffices U:∀e:ℕ,1≤e→e≤t→∃v<3^(k+t+1),f v=A ∧ ¬(3:ℤ)∣(v:ℤ)-x ∧
      fits 3 e d q ((v:ℤ)-x) (z v-z x) from U t P le_rfl
  intro e J
  induction e,J using Nat.le_induction with
  | base=>exact fun _=>⟨y,Y,E,N,M⟩
  | succ e J ih=>
    intro W
    obtain ⟨v,V,C,A₁,K⟩:=ih (by omega)
    exact advance L S G R H J W V C A₁ K
end Torus.Pencil.Arbor.Depth.Lens
