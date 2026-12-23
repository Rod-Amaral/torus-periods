import TorusFiveArborWordAxis
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

variable {S:Finset (ZMod p)}
def idx (S:Finset (ZMod p)) (α:ZMod p):ℕ:=(S.filter fun β=>β.val<α.val).card

omit [Fact p.Prime] in
theorem idx_lt (X:α∈S):idx S α<S.card:=by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun R=>lt_irrefl _ (mem_filter.mp (R X)).2⟩

theorem idx_le (S:Finset (ZMod p)) (α:ZMod p):idx S α≤α.val:=by
  unfold idx
  rw [←card_image_of_injective _ (ZMod.val_injective p),←card_range α.val]
  apply card_le_card
  intro i W
  obtain ⟨x,X,rfl⟩:=mem_image.mp W
  exact mem_range.mpr (by simpa using (mem_filter.mp X).2)

theorem idx_less (N:β∉S) (L:β.val<α.val):idx S α<α.val:=by
  have P:β∉S.filter (fun t=>t.val<α.val):=fun T=>N (mem_filter.mp T).1
  have M:=idx_le (insert β S) α
  rw [idx,filter_insert,ite_eq_left L,card_insert_of_notMem P] at M
  exact M

omit [Fact p.Prime] in
theorem idx_mono (X:α∈S) (H:α.val<β.val):idx S α< idx S β:=by
  apply card_lt_card
  refine ⟨fun y K=>mem_filter.mpr ⟨(mem_filter.mp K).1,(mem_filter.mp K).2.trans H⟩,?_⟩
  intro Q
  exact lt_irrefl _ (mem_filter.mp (Q (mem_filter.mpr ⟨X,H⟩))).2

theorem idx_injective (X:α∈S) (Y:β∈S) (E:idx S α=idx S β):α=β:=by
  rcases lt_trichotomy α.val β.val with L|L|L
  · exact False.elim ((idx_mono X L).ne E)
  · exact ZMod.val_injective p L
  exact False.elim ((idx_mono Y L).ne E.symm)

def put (A:Finset (Word p k)) (v:Word p k) (i:Fin k) (x:Word p k):Word p k:=
  atDigit v i x (idx (row A v i x) (x i))

def pack (A:Finset (Word p k)) (v:Word p k) (i:Fin k):Finset (Word p k):=
  A.image (put A v i)

theorem Axis.index (D:Axis v i) (A:Finset (Word p k)) (x:Word p k):
    (put A v i x i).val=idx (Sums.row A v i x) (x i):=by
  rw [put,D.here,ZMod.val_natCast_of_lt ((idx_le _ _).trans_lt (x i).val_lt)]

theorem Axis.missing (D:Axis v i) (X:x∈pack A v i):
    (x i).val<(Sums.row A v i x).card:=by
  obtain ⟨y,Y,rfl⟩:=mem_image.mp X
  rw [D.index,put,D.row]
  exact idx_lt (presentAt Y _ _)

#print axioms Axis.missing

end Torus.Compression.Sums
