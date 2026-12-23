import TorusFiveNearShare
namespace Torus.Near
open Ovals
variable {p q r a k j d:ℕ}

theorem close_labels (hq:q.Prime) (hp:p.Prime) (lt:q<p) (few:d<q)
    (wide:Wide q p d) (big:q*(p+1)≤tau (q*p) (q^k*p)+d) :
    Labels q (q^k) (p+1-d) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos hq.pos hp.pos)
    (Nat.mul_pos (Nat.pow_pos hq.pos (n:=k)) hp.pos)
  have h : Grid q p k d f := ⟨lt,cap,by rw [Fintype.card_fin];exact big,by omega⟩
  obtain ⟨x,hx⟩ := h.oval few
  exact h.kept_labels wide hx

theorem jump (hq:q.Prime) (hp:p.Prime) (range:Linear.Range q p)
    (few:d<q) (wide:Wide q p d)
    (gap:q^(Nat.clog q (p+1)-1)+d<p+1)
    (big:q*(p+1)≤tau (q*p) (q^k*p)+d) :
    tau (q*p) (q^k*p)=q*(p+1) := by
  have lt := Linear.smaller hq range
  have l := close_labels hq hp lt few wide big
  have h := (Tall.label_capacity (a:=1) (k:=k) (t:=p+1-d) hq
    (by decide) (by omega)).mp (by rwa [pow_one])
  have g : Nat.clog q (p+1)≤Nat.clog q (p+1-d) := by
    by_contra! e
    have := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1-d) (y:=Nat.clog q (p+1)-1)).mp (by omega)
    omega
  have e := (Linear.sharp (a:=1) hq (by decide) hp range k).mpr
    ((Nat.add_le_add_left (Nat.sub_le_sub_right g 1) _).trans h)
  simpa only [pow_one] using e

theorem tail (hr:r.Prime) (hp:p.Prime) (range:Linear.Range r p)
    (few:d<r) (wide:Wide r p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r*(p+1)≤q^(k+1)+d+1) : Mix.TailBound r 1 p q k := by
  intro j
  rw [pow_one]
  by_cases b : r*(p+1)≤tau (r*p) (r^j*p)+d
  · exact Or.inl (jump hr hp range few wide gap b)
  exact Or.inr (by omega)

#print axioms close_labels
#print axioms jump
#print axioms tail
end Torus.Near
