import TorusFiveHoleSlot
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}

def Vacant (p a b k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ x<p^(a+1), ∃ S:Finset (ℕ×ZMod p), S.card=k ∧
    ∀ w∈S, w.1≤b ∧ Shield p a w.1 z x w.2

theorem Vacant.begin (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) : Vacant p a b 0 z :=
  ⟨0,Nat.pow_pos (prime p).pos,∅,rfl,by simp⟩

theorem Vacant.keep (h:Feasible p (a+2) n z) (v:Vacant p a b k (child z i)) :
    Vacant p (a+1) b k z := by
  obtain ⟨x,hx,S,c,g⟩ := v
  exact ⟨put i x,put_lt i hx,S,c,fun w hw => ⟨(g w hw).1,(g w hw).2.branch h⟩⟩

theorem Vacant.step (h:Feasible p (a+2) n z) (v:Vacant p a b k (child z i))
    (act:Active (root p z)) {l:F} (li:l≠i) (eq:root p z l=root p z i) :
    Vacant p (a+1) b (k+1) z := by
  obtain ⟨x,hx,S,c,g⟩ := v
  obtain ⟨r,H⟩ := h.slot act li eq
  have ne : (0,r)∉S := fun t => (Nat.lt_irrefl 0)
    ((g _ t).2.pos (no_second h.lip h.free act i))
  refine ⟨put i x,put_lt i hx,insert (0,r) S,by rw [card_insert_of_notMem ne,c],?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl|u
  · exact ⟨Nat.zero_le _,H x hx⟩
  exact ⟨(g w u).1,(g w u).2.branch h⟩

theorem Vacant.up (lip:Lip p z) (q:Quiet p (a+1) z)
    (v:Vacant p a b k (Torus.Tree.cut p (a+1) z)) : Vacant p a (b+1) k z := by
  obtain ⟨x,hx,S,c,g⟩ := v
  let J (w:ℕ×F) : ℕ×F := (w.1+1,w.2)
  have inj : Function.Injective J := by
    rintro ⟨d,r⟩ ⟨e,s⟩ eq
    simpa [J] using eq
  refine ⟨x,hx,S.image J,by rw [card_image_of_injective _ inj,c],?_⟩
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  exact ⟨Nat.succ_le_succ (g u hu).1,(g u hu).2.lift lip q hx⟩

theorem Vacant.bound (h:Feasible p (a+1) n z) (le:n≤a+1+(b+1)) (v:Vacant p a b k z) :
    (a+1)*(p-1)+k ≤ (b+1)*(p-1)+1 := by
  obtain ⟨x,hx,S,c,g⟩ := v
  rw [←c]
  apply h.holes le hx _ (fun w hw => (g w hw).2.2.1)
  rintro ⟨d,r⟩ hw
  exact allowed_iff.mpr ⟨Nat.lt_succ_of_le (g _ hw).1,Or.inl (g _ hw).2.1⟩

#print axioms Vacant.step
#print axioms Vacant.bound
end Torus.Pencil
