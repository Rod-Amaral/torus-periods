import TorusFiveGrid

/-! A selected row contributes all five entries to the projected column
    associated with its first two coordinates. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x i j k : K} {u v s t : ℤ}

def ordinate (x i : K) := rep (P.F x i)+5*rep (P.A x i)

def grid : Grid := fun u v => ∃ x i, rep x+5*rep i ≡ u [ZMOD 25] ∧
  P.ordinate x i ≡ v [ZMOD 25]

def layer := (P.section1 0 0).base

def view (s t : ℤ) := P.layer.view (j:=0) (w:=2) (by decide)
  (show (s : ZMod 25).val < 5^2 from ZMod.val_lt _) 0 t

theorem regular (sn : (s:K) ≠ 0) (t : ℤ) : (P.view s t).regular := by
  refine Or.inl ⟨show 0<2 by decide,?_⟩
  change ¬ 5 ∣ (s : ZMod 25).val
  have e : s ≡ ((s : ZMod 25).val:ℤ) [ZMOD ((25:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  have h := e.of_dvd (by decide : ((5:ℕ):ℤ) ∣ ((25:ℕ):ℤ))
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast] at h
  exact fun q => sn (h.trans ((ZMod.natCast_eq_zero_iff _ _).mpr q))

theorem input (h : rep x+5*rep i ≡ u [ZMOD 25]) (k : K) :
    ((index x i k).val:ℤ) ≡ u [ZMOD 25] := by
  apply Int.ModEq.trans _ h
  rw [digits]
  exact Int.modEq_iff_dvd.mpr ⟨-rep k,by ring⟩

theorem image_value (ht : Valid T) (act : P.allActive) (x i k : K) :
    index x i k ∈ P.layer.pts ∧ P.layer.Z (index x i k) ≡ P.ordinate x i [ZMOD 25] := by
  have e : i ∈ (P.section1 x (P.F x i)).rows := P.rows_mem.mpr rfl
  obtain ⟨hx,ex⟩ := (P.section1 x (P.F x i)).point e k
  refine ⟨hx,?_⟩
  have eq : P.layer.Z (index x i k)=rep (P.F x i)+5*P.Z x i k := ex
  rw [eq,ordinate]
  obtain ⟨w,hw⟩ := five_dvd (P.Z x i k-rep (P.A x i)) (by
    rw [Int.cast_sub,cast_rep,sub_eq_zero];exact P.active_row ht (act x) i k)
  exact Int.modEq_iff_dvd.mpr ⟨-w,by omega⟩

theorem include_row (ht : Valid T) (act : P.allActive) (m : P.grid u v)
    (line : v ≡ s*u+t [ZMOD 25]) :
    5 ≤ ((P.view s t).col (u:K)).card := by
  obtain ⟨x,i,hu,hv⟩ := m
  have inj : Function.Injective (index x i) := (P.section0 x).inj i
  have sub : univ.image (index x i) ⊆ (P.view s t).col (u:K) := by
    intro w hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,ex⟩ := P.image_value ht act x i k
    have e : (((s : ZMod 25).val:ℤ)) ≡ s [ZMOD 25] := by
      change _ ≡ s [ZMOD ((25:ℕ):ℤ)]
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
      exact ZMod.natCast_zmod_val _
    have q := input hu k
    have congr := (ex.trans (hv.trans line)).trans (((e.mul q).add_right t).symm)
    apply P.layer.select (j:=0) (w:=2) (by decide)
      (show (s:ZMod 25).val < 5^2 from ZMod.val_lt _) 0 t hx (q:=(index x i k).val) (by ring)
    · rw [← sub_add_eq_sub_sub]
      exact Int.modEq_iff_dvd.mp congr.symm
    rw [ZMod.intCast_eq_intCast_iff]
    exact q.of_dvd (by decide)
  simpa only [card_image_of_injective _ inj,card_univ,ZMod.card] using card_le_card sub

#print axioms include_row
end Torus.Five.Profile.Board
