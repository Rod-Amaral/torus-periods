import TorusFiveArborWPower
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Half (m d:ℕ) := ∀p:ℕ,p.Prime → p∣m → 2*d<p ∨ (p=2 ∧ d≤1)

theorem Half.room (D:Half m d) : Room m d:=by
  intro p P S
  have:=D _ P S
  omega

theorem Half.works (hm:0<m) (D:Half m d) (k:ℕ) : Works m k d:=by
  apply assemble hm D.room
  intro p P S a
  let _:Fact p.Prime:=⟨P⟩
  rcases D _ P S with K|⟨_,K⟩
  · exact fun _ _ _=>Wronski.repair_prime K a _ k _ _
  have L:d*d<p:=lt_of_le_of_lt (by nlinarith: d*d≤1) P.one_lt
  exact fun _ _ _=>prime L a _ k _ _

theorem half_complete (hm:0<m) (D:Half m d) (B:Bound m k f V) (size:V.card+d=m*k) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧ Supplied m k f V g U :=
  (D.works hm k).complete hm ⟨B,size.ge⟩ size

theorem half_reconstruction (hm:0<m) (D:Half m d) (B:Bound m k f V) (size:V.card+d=m*k) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧
      ∀u:ℤ→ℤ,Local m u → (pick m u f V).card+(pick m u g U).card=k :=by
  obtain ⟨κ,g,U,W,S⟩:=half_complete hm D B size
  exact ⟨κ,g,U,W,fun _ L=>S.every hm L⟩

open Box Box.Cycle.Pattern

theorem half_layers (hm:0<m) (F:m.primeFactors.card≤2) (D:Half m d)
    (B:Bound m k f V) (size:V.card+d=m*k) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧
      Layers m (Sum.elim f g) k (V.disjSum U) :=by
  obtain ⟨κ,g,U,W,S⟩:=half_complete hm D B size
  exact ⟨κ,g,U,W,of_few hm F _ _ _ _ S.test⟩

open Transversal Strips

theorem half_projection [Fintype ι] {s:ℕ} (hm:0<m) (hr:0<r)
    (co:(r*s).Coprime (m*n)) (cap:Cap (r*m) (s*n) f)
    (size:Fintype.card ι+d=m*tau r s) (D:Half m d) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧
      ∀u:ℤ→ℤ,Local m u → (pick m u f univ).card+(pick m u g U).card=tau r s :=by
  let _:NeZero m:=⟨hm.ne'⟩
  exact half_reconstruction hm D (ofAtMost (projectionBound hr co cap)) (by rwa [card_univ])

end Torus.Projection.Energy.Fill
