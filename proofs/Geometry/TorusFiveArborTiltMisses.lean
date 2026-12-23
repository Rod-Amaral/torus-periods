import TorusFiveArborTiltThree
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable {X Y:ι→ZMod p} {q:ℕ} {x y:ℤ} {v:ℤ→ℤ}

omit [Fact p.Prime] in
theorem linked_digit (hq:q.Prime)
    (A:(f i).1 ≡ (f j).1 [ZMOD ↑(q^d:ℕ)])
    (N:¬(f i).2 ≡ (f j).2 [ZMOD ↑(q^(d+1):ℕ)]):Linked (q^a) f i j:=by
  intro b D H
  obtain ⟨k,_,rfl⟩:=(Nat.dvd_prime_pow hq).mp D
  by_cases L:k≤d
  · exact A.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ L))
  exact (N (H.of_dvd (Int.natCast_dvd_natCast.mpr
    (pow_dvd_pow _ (show d+1≤k by omega))))).elim

omit [Fact p.Prime] in
theorem Columnar.link (hm:0<m) (A:Columnar m f V X)
    (I:i∈V) (J:j∈V) (L:Linked m f i j) (E:X i=X j):i=j:=by
  have K:Together m f (insert i {j}):=by
    apply Together.attach (V:=V) (constant m (f j).1)
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨J,.refl _⟩)
    intro k hk
    rwa [mem_singleton.mp hk]
  obtain ⟨u,U,H⟩:=K.realize hm
  have R (k:ι) (hk:k∈insert i ({j}:Finset ι)) (m':k∈V):k∈pick m u f V:=by
    rw [←H] at hk
    exact mem_filter.mpr ⟨m',(mem_filter.mp hk).2⟩
  exact A.every hm U (R i (by simp) I) (R j (by simp) J) E

omit [Fact p.Prime] in
theorem Columnar.same (hq:q.Prime) (A:Columnar (q^a) f V X)
    (I:i∈V) (J:j∈V) (E:X i=X j) (B:(f i).1 ≡ (f j).1 [ZMOD ↑(q^d:ℕ)]):
    (f i).2 ≡ (f j).2 [ZMOD ↑(q^(d+1):ℕ)]:=by
  by_contra D
  exact D (by rw [A.link (Nat.pow_pos hq.pos) I J (linked_digit hq B D) E])

theorem Curves.misses (hq:q.Prime) (big:5≤p) (co:(q^a).Coprime p)
    (C:Curves (q^a) f V X Y) (U:Local (q^a) u) (I:i∈V)
    (B:∀j∈pick (q^a) u f V,(f i).1 ≡ (f j).1 [ZMOD ↑(q^d:ℕ)])
    (ne:Y i≠recordAt X Y (pick (q^a) u f V) (X i)):
    ((pick (q^a) u f V).filter fun j=>¬(f i).2 ≡ (f j).2 [ZMOD ↑(q^(d+1):ℕ)]).card≤2:=by
  by_contra! h
  apply ne
  apply C.three (Nat.pow_pos hq.pos) big co U I
  apply h.trans_le
  apply card_le_card
  intro j hj
  obtain ⟨J,K⟩:=mem_filter.mp hj
  exact mem_filter.mpr ⟨J,linked_digit hq (B _ J) K⟩

#print axioms Curves.misses

end Rigid

end Torus.Projection
