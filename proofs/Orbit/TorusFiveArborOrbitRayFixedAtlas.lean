import TorusFiveArborOrbitRayGroup

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] {A:ZMod (q^a)→Finset (XY p)} {x y:ZMod (q^a)}

variable (ha:0<a) (h:Multi (q^a) n p d f) (T:Atlas (q^a) p d f A)
    (D:separation (q^a) p d) (L:(discard f A x).card≤8*(q^a))
include ha h T D L

theorem Multi.color_agree {z:ℤ} (same:Fixed f (rest f A x) z)
    {i j:I} (U:i∈rest f A x) (B:projection p f i∈A x)
    (J:j∈rest f A x) (E:projection p f j∉A x):
    step q f z i=step q f z j:=by
  by_contra v
  obtain ⟨c,G⟩:=unit_reach ha J (Ne.symm v)
  obtain ⟨s,X⟩:=h.captured T D (h.rest_size L) same i c
  have Y:A s=A x:=rest_spot U B (X i (mem_part.mpr ⟨U,rfl⟩))
  exact E (Y ▸ X j G)

theorem Multi.color_fix (V:A y≠A x) (b:ℕ):Fixed f (rest f A x) (q^b:ℕ):=by
  obtain ⟨⟨u,U,B⟩,⟨v,W,E⟩⟩:=h.rest_colors T D L V
  induction b with
  | zero=>simp [Int.ModEq,Fixed]
  | succ b ih=>
    have H (j:I) (J:j∈rest f A x):step q f (q^b:ℕ) j=step q f (q^b:ℕ) v:=by
      by_cases Z:projection p f j∈A x
      · exact h.color_agree ha T D L ih J Z W E
      exact (h.color_agree ha T D L ih U B J Z).symm.trans
        (h.color_agree ha T D L ih U B W E)
    intro i I₀ j J
    exact next_fixed (q:=q) (b:=b) (f:=f) (ih i I₀ j J) ((H i I₀).trans (H j J).symm)

end Torus.Near
