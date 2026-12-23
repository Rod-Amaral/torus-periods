import TorusFiveTrioEqual
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}



theorem slice_pair (h:Feasible 3 4 9 z) (act:Active (root 3 z))
    (li:l≠i) (e:root 3 z l=root 3 z i) {y:ℕ} (hx:x<3^3) (hy:y<3^3) :
    z (put i x) ≡ z (put l y) [ZMOD 27] := by
  have b:=slice_prefix h act li e
  have c:=slice_prefix h act li.symm e.symm
  have sub {u:ℕ→ℤ} (m:Prefix 3 3 2 u) : Prefix 3 3 1 u :=
    fun a ha b hb => (pow_dvd_pow _ (by decide:1≤2)).trans (m a ha b hb)
  have f:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^1]:=by
    rw [pow_one]
    change z (put i 0)≡z (put l 0) [ZMOD (3:ℕ)]
    rw [←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip]
    exact e.symm
  have tight (d:ℕ) (hd:1≤d) : 8≤heightIndex 3 (2+1)+d:=by
    rw [show 2+1=(3:ℕ) from rfl, three_cost]; omega
  have t:=h.same_next (a:=2) (n:=8) (by decide)
    (tight 1 (by decide)) (sub b) (sub c) li f
  have g:=h.same_next (a:=2) (n:=8) (by decide) (tight 2 (by decide)) b c li t
  change z (put i x) ≡ z (put l y) [ZMOD (3:ℤ)^(2+1)]
  exact (b.mod_put h.lip hx (by decide)).trans (g.trans (c.mod_put h.lip (by decide) hy))

theorem active_pair (h:Feasible 3 4 9 z) (act:Active (root 3 z)) :
    ∃i l:T,l≠i ∧ ∃v:ℤ,∀s:T,s=i ∨ s=l→∀x<3^3,z (put s x)≡v [ZMOD 27] := by
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  refine ⟨i,l,li,z (put i 0),?_⟩
  intro s ne x hx
  rcases ne with rfl|rfl
  · exact (slice_prefix h act li e).mod_put h.lip hx (by decide)
  exact slice_pair h act li.symm e.symm hx (by decide)

#print axioms active_pair

end Torus.Pencil.Trio
