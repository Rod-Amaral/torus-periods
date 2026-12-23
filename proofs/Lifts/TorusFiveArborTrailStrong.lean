import TorusFiveArborTrailMatch
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

variable {ι:Type} {R:ι→ι→Prop} {E I:Finset ι}


omit [Fact p.Prime] in
theorem Together.sub (K:Together p d z S) (V:T⊆S) : Together p d z T :=
  fun _ X _ Y=>K _ (V X) _ (V Y)

theorem lots (H:Feasible p m (m+d+1) z) (L:S⊆range (p^m)) (K:Together p d z S)
    (r:ZMod p) (V:p^m<b+bill p m b) (R:2*k+b≤S.card+1) :
    Pairs (meets m d z r) S k := by
  apply pairing (fun _=>noSelf) _ R
  intro T Y B
  exact required H (Y.trans L) (K.sub Y) r B (by omega)

theorem aggregate (H:Feasible p m (m+(a+t)+1) z) (L:S⊆range (p^m)) (K:Together p t z S)
    (r:ZMod p) (V:p^m<b+bill p m b) (R:2*k+p^a*b≤S.card+1) :
    Pairs (meets m (a+t) z r) S k := by
  apply pairing (fun _=>noSelf) _ R
  intro T Y B
  obtain ⟨x,_,F⟩:=path (K.sub Y) (card_pos.mp (show 0<T.card by omega)) a
  let W:=level p (a+t) z T x
  have C:b<W.card:=Nat.lt_of_mul_lt_mul_left (B.trans_le (F a le_rfl))
  have D:Together p (a+t) z W:=by
    intro u U v Y
    have I:=dvd_sub (mem_filter.mp Y).2 (mem_filter.mp U).2
    rwa [sub_sub_sub_cancel_right] at I
  have X:W⊆T:=filter_subset _ _
  obtain ⟨u,U,v,Z,A⟩:=required H (X.trans (Y.trans L)) D r C (by omega)
  exact ⟨u,X U,v,X Z,A⟩

theorem many729 (H:Feasible 3 6 14 z) (L:S⊆range 729) (K:Together 3 7 z S)
    (R:2*k+216≤S.card+1) (r:ZMod 3): Pairs (meets 6 7 z r) S k :=
  lots (b:=216) (d:=7) H L K r (by decide) R

theorem spread729 (H:Feasible 3 6 14 z) (r:ZMod 3) (L:S⊆range 729)
    (K:Together 3 6 z S) (R:2*k+648≤S.card+1):
    Pairs (meets 6 7 z r) S k :=
  aggregate (a:=1) (b:=216) (t:=6) H L K r (by decide) R

theorem many243 (H:Feasible 3 5 12 z) (L:S⊆range 243) (K:Together 3 6 z S)
    (R:2*k+81≤S.card+1) (r:ZMod 3): Pairs (meets 5 6 z r) S k :=
  lots (b:=81) (d:=6) H L K r (by decide) R

end Torus.Chain.Canopy
