import TorusFivePairs

/-! Two common heavy colors cannot occur. -/
namespace Torus.Five.Layer
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (L : Layer T) {b h : K}

theorem flat (ht : Valid T) (lev : L.d = 2)
    (H : ∀ i, L.Heavy i h) (B : ∀ i, L.Heavy i b) (bh : b ≠ h) (i : K) :
    ∃ c : K, ∀ j, ∀ y ∈ L.group i h j, (dropDigit (L.Z y) h:K) = c := by
  obtain ⟨x,hx⟩ := L.any_row (H i) 0
  refine ⟨(dropDigit (L.Z x) h:K),?_⟩
  intro j y hy
  by_cases z : j = 0
  · subst j
    exact L.stable ht lev (B i) bh 0 x hx y hy
  by_contra ne
  let s := ((dropDigit (L.Z y) h:K)-dropDigit (L.Z x) h)/j
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) z
  let l := i+(b-h)/s
  have il : i ≠ l := by
    intro e
    have e' : (b-h)/s = 0 := by unfold l at e;linear_combination -e
    exact div_ne_zero (sub_ne_zero.mpr bh) sn e'
  have el : b = h+s*(l-i) := by
    unfold l
    rw [add_sub_cancel_left,mul_div_cancel₀ _ sn]
    ring
  apply z (L.comparePair ht lev il ⟨H i,b,bh,B i⟩ ⟨B l,h,bh.symm,H l⟩ sn el hy hx ?_)
  unfold s
  rw [div_mul_cancel₀ _ z]
  ring

def deeper (lev : L.d = 2) (h : K) : Layer T where
  pts := L.pts.filter fun x => (L.Z x:K) = h
  d := 3
  le := le_rfl
  a := L.a + 25*rep h
  Z x := dropDigit (L.Z x) h
  value := by
    intro x hx
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    rw [L.value _ mx,lev]
    linear_combination 25*(digits ex)

theorem common (ht : Valid T) (lev : L.d = 2)
    (H : ∀ i, L.Heavy i h) (B : ∀ i, L.Heavy i b) (bh : b ≠ h) : False := by
  choose f hf using L.flat ht lev H B bh
  let M := L.deeper lev h
  have eq (i j : K) : M.group i (f i) j = L.group i h j := by
    ext x
    constructor
    · intro hx
      obtain ⟨mx,loc,_⟩ := mem_filter.mp hx
      obtain ⟨mx,e⟩ := mem_filter.mp mx
      exact mem_filter.mpr ⟨mx,loc,e⟩
    intro hx
    have d := hf i j x hx
    obtain ⟨mx,loc,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mx,e⟩,loc,d⟩
  have fixed (i : K) (_ : True) : M.Stable i (f i) := by
    intro j x hx y hy
    apply M.frozen ht (d:=2) rfl hx hy
    rw [eq] at hx
    exact L.across lev hx B bh
  obtain ⟨G,lay,_,size,_⟩ := M.assemble f (fun _ => True) fixed
  apply G.excluded ht (by rw [lay];rfl)
  intro i j
  rw [size _ trivial,eq]
  exact H i j

#print axioms common
end Torus.Five.Layer
