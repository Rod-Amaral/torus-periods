import TorusFiveArborTiltSaturated
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- Number of entries in one column and one class of the first d height digits. -/
noncomputable def cell (p a d:ℕ) (f:ι→Point) (V:Finset ι) (x y:ℤ):ℕ:=
  (V.filter fun i=> (f i).1 ≡ x [ZMOD (p:ℤ)^a] ∧
    (f i).2 ≡ y [ZMOD (p:ℤ)^d]).card

theorem flip {x w:ℤ} (e:x ≡ w [ZMOD (p:ℤ)^d]) (y:ℤ):
    Compatible p a (fun z=>if z ≡ y [ZMOD (p:ℤ)^(d+1)] then w else x):=by
  intro j hj l t h
  dsimp only
  by_cases le:j≤d
  · have eq:=e.of_dvd (pow_dvd_pow _ le)
    split <;> split
    · exact .refl _
    · exact eq.symm
    · exact eq
    · exact .refl _
  have g:=h.of_dvd (pow_dvd_pow (p:ℤ) (show d+1≤j by omega))
  have eq:l ≡ y [ZMOD (p:ℤ)^(d+1)] ↔ t ≡ y [ZMOD (p:ℤ)^(d+1)]:=
    ⟨fun u=>g.symm.trans u,fun u=>g.trans u⟩
  simp only [eq]
  exact .refl _

theorem Balanced.sameCell (hp:p.Prime) (B:Balanced (p^a) k f V) {x w:ℤ}
    (e:x ≡ w [ZMOD (p:ℤ)^d]) (y:ℤ):
    cell p a (d+1) f V x y=cell p a (d+1) f V w y:=by
  let u (z:ℤ):=if z ≡ y [ZMOD (p:ℤ)^(d+1)] then w else x
  have H:Universal p a k f V:=(B.partition hp).universal
  have L:=H u (flip e y)
  have R:=H (fun _=>x) (fun _ _ _ _ _=>.refl _)
  have E:cell p a (d+1) f V x y+(V.filter (fun i=>Picks p a u (f i))).card=
      cell p a (d+1) f V w y+(V.filter (fun i=>Picks p a (fun _=>x) (f i))).card:=by
    unfold cell
    rw [card_filter,card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases D:(f i).2 ≡ y [ZMOD (p:ℤ)^(d+1)] <;>
      by_cases X:(f i).1 ≡ x [ZMOD (p:ℤ)^a] <;>
      by_cases W:(f i).1 ≡ w [ZMOD (p:ℤ)^a] <;> simp [Picks,u,D,X,W]
  rw [L,R] at E
  exact Nat.add_right_cancel E

#print axioms Balanced.sameCell

end Torus.Projection
