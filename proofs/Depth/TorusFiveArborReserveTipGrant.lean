import TorusFiveArborReserveTipAmount
namespace Torus.Pencil.Arbor.Depth.Tip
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
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}
variable {V:ℕ→ℤ}
noncomputable def pick (V:ℕ→ℤ) (d:ℕ) (u:ℤ):ℕ:=
  if h:∃x<27,V x%(3^d)=u then h.choose else 0
noncomputable def grant (z V:ℕ→ℤ) (i l o:F): Policy 3 :=
  fun x d r=>(243-outside (d+3) r z i l o (pick V d (V x%(3^d))))/27

theorem grant_local (z:ℕ→ℤ) (i l o:F) (P:(3:ℤ)^d∣V y-V x) (r:F):
    grant z V i l o x d r=grant z V i l o y d r:=by
  have E:V x%(3^d)=V y%(3^d):=Int.modEq_iff_dvd.mpr P
  rw [grant,grant,E]

theorem grant_at (L:Lip 3 z) (N:Normal 3 (tip z i l o) V)
    (X:x<27) (d:ℕ) (r:F):
    grant z V i l o x d r=(243-outside (d+3) r z i l o x)/27:=by
  have P:∃y<27,V y%(3^d)=V x%(3^d):=⟨x,X,rfl⟩
  rw [grant,pick,dite_eq_left P]
  obtain ⟨Y,E⟩:=P.choose_spec
  have W:(3:ℤ)^d∣V x-V P.choose:=Int.modEq_iff_dvd.mp E
  have F₁:(3:ℤ)^(d+3)∣tip z i l o x-tip z i l o P.choose:=by
    rw [N.diff Y X,add_comm,pow_add]
    exact mul_dvd_mul_left _ W
  rw [same_outside L F₁]

theorem grant_valid (H:Feasible 3 6 14 z) (N:Normal 3 (tip z i l o) V)
    (X:x<27) (W:(d,r)∈Torus.Tree.Allowed 3 5):
    load 3 d r V x≤grant z V i l o x d r ∧ grant z V i l o x d r≤9 ∧
      outside (d+3) r z i l o x+27*grant z V i l o x d r≤243:=by
  obtain ⟨D,S⟩:=allowed_iff.mp W
  have K:load 6 (d+3) r z (put i (put l (put o x)))≤243:=by
    rcases S with R|R
    · exact load_any H.free (put_lt i (put_lt l (put_lt o X))) R
    exact top_limit H.free (by omega) (put_lt i (put_lt l (put_lt o X))) _
  rw [outside_eq H.lip,N.shift X] at K
  rw [grant_at H.lip N X]
  omega



theorem grant_account (H:Feasible 3 6 14 z) (N:Normal 3 (tip z i l o) V)
    (T:Tint 3 6 2 z f) (G:378≤groupSize 3 6 f A)
    (Q:135≤groupSize 3 5 (f ∘ put i) A) (J:54≤groupSize 3 4 (f ∘ put i ∘ put l) A)
    (K:Gain 5 3 (child z i) (f ∘ put i) A)
    (S:Solid 3 3 (f ∘ put i ∘ put l ∘ put o) A):
    Account 3 3 4 2 V (grant z V i l o):=by
  refine ⟨fun D=>grant_local z i l o D,?_,?_⟩
  · intro x X d r W
    obtain ⟨U,L,_⟩:=grant_valid H N X W
    exact ⟨U,L⟩
  intro x X
  have B:=amount H.lip T G Q J K (o:=o) X (S x X)
  have D:(∑w∈Torus.Tree.Allowed 3 5,outside (w.1+3) w.2 z i l o x)+
      27*(∑w∈Torus.Tree.Allowed 3 5,grant z V i l o x w.1 w.2)≤
      ∑_∈Torus.Tree.Allowed 3 5,243:=by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    rintro ⟨d,r⟩ W
    exact (grant_valid H N X W).2.2
  rw [sum_const,allowed_size (by decide:0<5),smul_eq_mul] at D
  change (∑w∈Torus.Tree.Allowed 3 5,grant z V i l o x w.1 w.2)≤72
  omega

end Torus.Pencil.Arbor.Depth.Tip
