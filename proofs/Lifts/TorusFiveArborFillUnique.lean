import TorusFiveArborFillProduct
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


variable {g:κ→Point} {U:Finset κ}

noncomputable def mult (m:ℕ) (f:ι→Point) (V:Finset ι) (P:Point) :=
  (V.filter fun i=>Same m P (f i)).card

theorem mult_le (A:Pass m t c P) :
    mult m f V P≤(pick m (fun y=>t*y+c) f V).card :=by
  apply card_le_card
  intro i I
  exact mem_filter.mpr ⟨(mem_filter.mp I).1,A.move (mem_filter.mp I).2⟩

theorem mult_mono (hm:0<m) (D:Room m d) (K:U.card≤d)
    (H:∀t c:ℤ, (pick m (fun y=>t*y+c) f V).card ≤ (pick m (fun y=>t*y+c) g U).card)
    (P:Point) : mult m f V P ≤ mult m g U P :=by
  obtain ⟨t,c,A,B⟩:=isolate hm D K g P
  apply ((mult_le A).trans (H t c)).trans
  apply card_le_card
  intro i I
  obtain ⟨J,T⟩:=mem_filter.mp I
  exact mem_filter.mpr ⟨J,B _ J T⟩

theorem unique {α:Type} {h:α→Point} {S:Finset α}
    (hm:0<m) (D:Room m d) (K:U.card≤d) (L:S.card≤d)
    (A:Supplied m k f V g U) (B:Supplied m k f V h S) (P:Point) :
    mult m g U P=mult m h S P :=by
  apply le_antisymm
  · exact mult_mono hm D L (fun t c=>le_of_eq (Nat.add_left_cancel ((A t c).trans (B t c).symm))) P
  exact mult_mono hm D K (fun t c=>le_of_eq (Nat.add_left_cancel ((B t c).trans (A t c).symm))) P

theorem joint (m:ℕ) (u:ℤ→ℤ) (f:ι→Point) (V:Finset ι) (g:κ→Point) (U:Finset κ) :
    pick m u (Sum.elim f g) (V.disjSum U)=(pick m u f V).disjSum (pick m u g U):=by
  ext i
  rw [pick,mem_filter]
  cases i <;>simp [pick,mem_filter]

theorem Supplied.test (A:Supplied m k f V g U):
    AffineTest m k (Sum.elim f g) (V.disjSum U) :=by
  intro t c
  rw [joint,card_disjSum]
  exact A t c

theorem Supplied.every (A:Supplied m k f V g U) (hm:0<m) {u:ℤ→ℤ} (L:Local m u):
    (pick m u f V).card+(pick m u g U).card=k :=by
  rw [←card_disjSum,←joint]
  exact A.test.every hm L

theorem reconstruction (hm:0<m) (D:Small m d) (B:Bound m k f V) (size:V.card+d=m*k) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧
      ∀u:ℤ→ℤ,Local m u → (pick m u f V).card+(pick m u g U).card=k :=by
  obtain ⟨κ,g,U,W,S⟩:=complete hm D B size
  exact ⟨κ,g,U,W,fun _ L=>S.every hm L⟩

end Torus.Projection.Energy.Fill
