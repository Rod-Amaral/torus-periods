import TorusArc

/-!
# Segre's tangent identity

Represent nonvertical directions by slopes. Evaluate their line equations
at y and multiply over the directions through x, leaving out xy. The product
over finite slopes is evaluated by Wilson's theorem. Switching from slopes
to the actual secant vectors gives a factor independent of y. Once divided
out, the remaining tangent product is the reciprocal of a product of
determinants, so interchanging x and y changes only a sign.
-/

namespace Torus
namespace TangentProof

open Finset
variable {p : ℕ} [Fact p.Prime]

def dir (x y : XY p) : Option (ZMod p) :=
  if y.1 - x.1 = 0 then none else some ((y.2-x.2)/(y.1-x.1))

def coeff (x y : XY p) : ZMod p :=
  if y.1 - x.1 = 0 then y.2-x.2 else y.1-x.1

def ev (x : XY p) : Option (ZMod p) → XY p → ZMod p
  | none, y => -(y.1-x.1)
  | some t, y => y.2-x.2 - t*(y.1-x.1)

theorem coeff_ne {x y : XY p} (hne : x ≠ y) : coeff x y ≠ 0 := by
  unfold coeff
  split
  · intro h
    exact hne (Prod.ext (sub_eq_zero.mp (by assumption)).symm (sub_eq_zero.mp h).symm)
  · assumption

theorem ev_van (x y : XY p) : ev x (dir x y) y = 0 := by
  unfold dir
  split
  · simp [ev, *]
  · rename_i h
    simp [ev, div_mul_cancel₀ _ h]

theorem det_ev (x y z : XY p) : det x y z = coeff x y * ev x (dir x y) z := by
  unfold dir coeff det
  split
  · rename_i h
    rw [h,ev]
    ring
  · rename_i h
    rw [ev]
    field_simp [h]

private theorem finite_slopes (a b : ZMod p) (ha : a ≠ 0) :
    ∏ m ∈ univ.erase (b/a), (b - m*a) = -1 := by
  have hn (m : ZMod p) (h : m ∈ univ.erase (b/a)) : b - m*a ≠ 0 := by
    intro hz
    exact (mem_erase.mp h).1 ((div_eq_iff ha).mpr (sub_eq_zero.mp hz)).symm
  have eq : ∏ m ∈ univ.erase (b/a), (b - m*a) = ∏ u : (ZMod p)ˣ, (u : ZMod p) := by
    refine prod_bij (fun m h => Units.mk0 _ (hn m h)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro m hm n hnn e
      have hh : b - m*a = b - n*a := congrArg Units.val e
      exact mul_right_cancel₀ ha (sub_right_injective hh)
    · intro u _
      have e : b - (b-u)/a*a = (u : ZMod p) := by rw [div_mul_cancel₀ _ ha, sub_sub_cancel]
      have h : (b-u)/a ∈ univ.erase (b/a) := by
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro he
        rw [he, div_mul_cancel₀ _ ha, sub_self] at e
        exact u.ne_zero e.symm
      exact ⟨_,h, Units.ext e⟩
  rw [eq,← Units.coe_prod (fun u : (ZMod p)ˣ => u),FiniteField.prod_univ_units_id_eq_neg_one]
  simp

theorem all_dirs (x y : XY p) :
    ∏ m ∈ univ.erase (dir x y), ev x m y = coeff x y := by
  unfold dir coeff
  split
  · rename_i h
    calc
      _ = ∏ m : ZMod p, ev x (some m) y := by
        symm
        refine prod_bij (fun m _ => some m) (by simp) (by simp) ?_ (by simp)
        rintro (_|m) hm
        · simp at hm
        · exact ⟨m,mem_univ _,rfl⟩
      _ = _ := by simp [ev,h,ZMod.card,ZMod.pow_card]
  · rename_i h
    let m := (y.2-x.2)/(y.1-x.1)
    have hn : none ∈ univ.erase (some m) := by simp
    rw [← mul_prod_erase _ _ hn,ev]
    have eq : (∏ t ∈ (univ.erase (some m)).erase none, ev x t y) =
        ∏ t ∈ univ.erase m, (y.2-x.2 - t*(y.1-x.1)) := by
      symm
      refine prod_bij (fun t _ => some t) (by simp) (by simp) ?_ (by simp [ev])
      rintro (_|t) ht
      · simp at ht
      · exact ⟨t,by simpa using ht,rfl⟩
    rw [eq,finite_slopes _ _ h]
    simp

variable {s : Finset (XY p)} {x y : XY p} {d : ℕ}

def missing (s : Finset (XY p)) (x : XY p) :=
  univ \ (s.erase x).image (dir x)

theorem inj (hs : Arc s) (hx : x ∈ s) : Set.InjOn (dir x) ↑(s.erase x) := by
  intro u hu v hv e
  obtain ⟨ux,us⟩ := mem_erase.mp hu
  obtain ⟨vx,vs⟩ := mem_erase.mp hv
  by_contra hn
  apply hs x hx u us v vs ux.symm vx.symm hn
  rw [det_ev,e,ev_van,mul_zero]

theorem missing_card (hs : Arc s) (hx : x ∈ s) (hc : s.card+d=p+2) :
    (missing s x).card = d := by
  rw [missing,card_sdiff_of_subset (subset_univ _),card_image_iff.mpr (inj hs hx),
    card_erase_of_mem hx,card_univ,Fintype.card_option,ZMod.card]
  have := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  omega

theorem decompose (hs : Arc s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    (∏ m ∈ missing s x, ev x m y) *
      ∏ z ∈ (s.erase x).erase y, ev x (dir x z) y = coeff x y := by
  let L := (s.erase x).image (dir x)
  have he : dir x y ∈ L := mem_image_of_mem _ (mem_erase.mpr ⟨hxy.symm,hy⟩)
  have dm : missing s x = (univ.erase (dir x y)) \ (L.erase (dir x y)) := by
    change univ \ L = _
    ext m
    by_cases h : m = dir x y
    · simp [h,he]
    · simp [h]
  have e : (∏ z ∈ (s.erase x).erase y, ev x (dir x z) y) =
      ∏ m ∈ L.erase (dir x y), ev x m y := by
    refine prod_bij (fun z _ => dir x z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨zy,zs⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun h => zy (inj hs hx zs (mem_erase.mpr ⟨hxy.symm,hy⟩) h),
        mem_image_of_mem _ zs⟩
    · intro u hu v hv eq
      exact inj hs hx (mem_erase.mp hu).2 (mem_erase.mp hv).2 eq
    · intro m hm
      obtain ⟨ne,mem⟩ := mem_erase.mp hm
      obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
      exact ⟨z,mem_erase.mpr ⟨mt (congrArg (dir x)) ne,hz⟩,rfl⟩
  rw [dm,e, prod_sdiff (erase_subset_erase _ (subset_univ _)), all_dirs]

def norm (s : Finset (XY p)) (x : XY p) :=
  ∏ z ∈ s.erase x, coeff x z

def prodD (s : Finset (XY p)) (x y : XY p) :=
  ∏ z ∈ (s.erase x).erase y, det x z y

theorem norm_ne (s : Finset (XY p)) (x : XY p) : norm s x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hz => coeff_ne (mem_erase.mp hz).1.symm

theorem identity (hs : Arc s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    (norm s x)⁻¹ * (∏ m ∈ missing s x, ev x m y) * prodD s x y = 1 := by
  rw [prodD]
  simp_rw [det_ev]
  rw [prod_mul_distrib]
  have h := decompose hs hx hy hxy
  have he := prod_erase_mul (s.erase x) (coeff x) (mem_erase.mpr ⟨hxy.symm,hy⟩)
  rw [← h] at he
  rw [← inv_mul_cancel₀ (norm_ne s x)] -- regroup only on the right
  nth_rw 3 [norm]
  rw [← he]
  ac_rfl

theorem prodD_ne (hs : Arc s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    prodD s x y ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro z hz
  obtain ⟨zy,zs⟩ := mem_erase.mp hz
  obtain ⟨zx,zs⟩ := mem_erase.mp zs
  exact hs x hx z zs y hy zx.symm hxy zy

theorem flip (ho : 2 < p) (hc : s.card+d=p+2) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    prodD s y x = (-1:ZMod p)^(d+1) * prodD s x y := by
  have hp : p.Prime := Fact.out
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have card : ((s.erase x).erase y).card = s.card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx]
    omega
  have parity : (-1:ZMod p)^((s.erase x).erase y).card = (-1:ZMod p)^(d+1) := by
    rw [card,neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=ZMod p) (d+1)]
    have := card_pos.mpr (show ((s.erase x)).Nonempty from ⟨y,mem_erase.mpr ⟨hxy.symm,hy⟩⟩)
    rw [card_erase_of_mem hx] at this
    congr 1
    omega
  have neg (z : XY p) : det y z x = -1 * det x z y := by unfold det; ring
  unfold prodD
  rw [erase_right_comm]
  simp_rw [neg]
  rw [prod_mul_distrib,prod_const,parity]

theorem make (ho : 2 < p) (hs : Arc s) (hc : s.card+d=p+2) : Nonempty (Tangents s d) := by
  let order (x : XY p) (hx : x ∈ s) := (equivFinOfCardEq (missing_card hs hx hc)).symm
  let line (x : XY p) (i : Fin d) : XY p → ZMod p :=
    if hx : x ∈ s then ev x (order x hx i).val else fun _ => 0
  have prods (x : XY p) (hx : x ∈ s) (y : XY p) :
      ∏ i, line x i y = ∏ m ∈ missing s x, ev x m y := by
    rw [← prod_coe_sort (missing s x) (fun m => ev x m y)]
    exact Fintype.prod_equiv (order x hx) _ _ (by simp [line,hx])
  have eq (x : XY p) (hx : x ∈ s) (y : XY p) (hy : y ∈ s) (hxy : x ≠ y) :
      (norm s x)⁻¹ * (∏ i, line x i y) * prodD s x y = 1 := by
    rw [prods x hx]
    exact identity hs hx hy hxy
  refine ⟨⟨fun x => (norm s x)⁻¹,line,?_,?_,?_,?_⟩⟩
  · intro x hx i
    simp only [line,dite_eq_left hx]
    cases (order x hx i).val with
    | none => exact ⟨-1,0,x.1,fun y => by rw [ev]; ring⟩
    | some m => exact ⟨-m,1,m*x.1-x.2,fun y => by rw [ev]; ring⟩
  · intro x hx i
    simp only [line,dite_eq_left hx]
    cases (order x hx i).val <;> simp [ev]
  · intro x hx y hy hxy hn
    have e := eq x hx y hy hxy
    rw [hn,zero_mul] at e
    exact zero_ne_one e
  · intro x hx y hy hxy
    apply mul_right_cancel₀ (prodD_ne hs hx hy hxy)
    refine ((eq x hx y hy hxy).trans (eq y hy x hx hxy.symm).symm).trans ?_
    rw [flip ho hc hx hy hxy]
    ac_rfl

end TangentProof

theorem tangents {p d : ℕ} (hp : p.Prime) (ho : 2 < p)
    {s : Finset (XY p)} (hs : Arc s) (hc : s.card+d=p+2) (_hsize : 3 ≤ s.card) :
    Nonempty (Tangents s d) := by
  let : Fact p.Prime := ⟨hp⟩
  exact TangentProof.make ho hs hc

end Torus
