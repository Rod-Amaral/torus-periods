import TorusFiveBraidBoard

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

noncomputable def Board.on (P D : Point) := univ.filter fun i => OnRay (W a) (H a) P (B.f i) D

theorem Board.paired (co : Nat.Coprime 2 (p*n)) (P : Point) {D : Point} (d : short a D) :
    regular (B.on P D) B.X B.Y := by
  intro i hi t
  let c := B.proj t i
  have fix (j) : j∈B.slice t c ↔ B.X j-B.X i=t*(B.Y j-B.Y i) := by
    rw [B.mem]
    dsimp only [c,Board.proj]
    rw [mul_sub]
    constructor <;> intro H <;> linear_combination H
  have through := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := B.section co t c
  obtain ⟨u,eu⟩ := e.surjective ⟨i,B.mem.mpr rfl⟩
  have ei : (e u).val=i := congrArg Subtype.val eu
  obtain ⟨v,⟨ne,hv⟩,uniq⟩ := mate he d u
  change OnRay _ _ (B.f (e u)) (B.f (e v)) D at hv
  rw [ei] at hv
  refine ⟨(e v).val,⟨mem_filter.mpr ⟨mem_univ _,(on_iff through).mpr hv⟩,
    fun eq => ne (e.injective (Subtype.ext (ei.trans eq))), (fix _).mp (e v).property⟩,?_⟩
  rintro j ⟨hj,ij,h⟩
  obtain ⟨w,ew⟩ := e.surjective ⟨j,(fix _).mpr h⟩
  have ej : (e w).val=j := congrArg Subtype.val ew
  have uw : u≠w := fun he => ij (ei.symm.trans ((congrArg (fun x => (e x).val) he).trans ej))
  have eq : w=v := uniq w ⟨uw,by
    rw [ei,ej]
    exact (on_iff through).mp (mem_filter.mp hj).2⟩
  rwa [←eq,eq_comm]


omit [Fact p.Prime] in
theorem Board.line {P D : Point} {i j l} (hi : i∈B.on P D) (hj : j∈B.on P D) (hl : l∈B.on P D) :
    Line (W a) (H a) (B.f i) (B.f j) (B.f l) := by
  obtain ⟨u,x,y⟩ := (on_iff (mem_filter.mp hi).2).mp (mem_filter.mp hj).2
  obtain ⟨v,r,s⟩ := (on_iff (mem_filter.mp hi).2).mp (mem_filter.mp hl).2
  exact ⟨u,v,D.1,D.2,x,y,r,s⟩


def Board.col (t : ℤ) (i : Idx a p) : ZMod (W a) := ↑((B.f i).1-t*(B.f i).2)

omit [Fact p.Prime] in
theorem Board.vertical (t : ℤ) (i j : Idx a p) :
    j∈B.on (B.f i) (t,1) ↔ B.col t j=B.col t i := by
  rw [Board.on,mem_filter,Board.col,Board.col,ZMod.intCast_eq_intCast_iff]
  have dvd : (↑(W a):ℤ) ∣ (↑(H a):ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
  constructor
  · rintro ⟨_,u,x,y⟩
    have e := (y.of_dvd dvd).mul_left t
    dsimp only at e x
    rw [mul_one,mul_comm t u] at e
    have z := Int.modEq_iff_dvd.mp (x.trans e.symm)
    apply Int.modEq_iff_dvd.mpr
    convert z using 1
    ring
  intro eq
  refine ⟨mem_univ _,(B.f j).2-(B.f i).2,?_,by simp⟩
  apply Int.modEq_iff_dvd.mpr
  convert Int.modEq_iff_dvd.mp eq using 1
  ring

theorem Board.vertical_size (co : Nat.Coprime 2 (p*n)) (t : ℤ) (i : Idx a p) :
    (B.on (B.f i) (t,1)).card=2*p := by
  let S := part univ (B.col t)
  have ub (v) (_ : v∈univ) : (S v).card ≤ 2*p := by
    let e := (equivFin (S v)).symm
    have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
    have h (x) := (mem_part.mp (e x).property).2
    have cap : HasCap p n (S v).card := by
      refine ⟨fun x => B.f (e x),?_⟩
      intro x y z xy xz yz L
      have g (u) : (e u).val∈B.on (B.f (e x)) (t,1) := (B.vertical t _ _).mpr ((h u).trans (h x).symm)
      exact B.avoid co (inj.ne xy) (inj.ne xz) (inj.ne yz) (B.line (g x) (g y) (g z)) L
    exact row_bound (Tree.prime p).pos cap
  have sm : ∑ v, (S v).card=∑ _v : ZMod (W a), 2*p := by
    unfold S
    rw [Average.total]
    simp [Idx,ZMod.card]
    ring
  have eq : B.on (B.f i) (t,1) = S (B.col t i) := by
    ext j
    rw [B.vertical]
    simp [S,mem_part]
  rw [eq]
  exact (sum_eq_sum_iff_of_le ub).mp sm _ (mem_univ _)

theorem Board.vertical_pair (co : Nat.Coprime 2 (p*n)) (t : ℤ) (i : Idx a p) :
    regular (B.on (B.f i) (t,1)) B.X B.Y := by
  let S := B.on (B.f i) (t,1)
  intro x hx l
  let T := part S (B.proj l)
  have ub (v) (_ : v∈univ) : (T v).card≤2 := by
    by_contra! h
    obtain ⟨u,hu,w,hw,y,hy,uw,uy,wy⟩ := two_lt_card.mp h
    have both {j} (hj : j∈T v) : j∈S ∧ j∈B.slice l v :=
      ⟨(mem_part.mp hj).1,B.mem.mpr (mem_part.mp hj).2⟩
    exact B.avoid co uw uy wy (B.line (both hu).1 (both hw).1 (both hy).1)
      (B.right (both hu).2 (both hw).2 (both hy).2)
  have sm : ∑ v, (T v).card=∑ _v : ZMod p, 2 := by
    unfold T S
    rw [Average.total,B.vertical_size co]
    simp [ZMod.card,mul_comm]
  have eq := (sum_eq_sum_iff_of_le ub).mp sm (B.proj l x) (mem_univ _)
  have inx : x∈T (B.proj l x) := mem_part.mpr ⟨hx,rfl⟩
  have one := card_erase_of_mem inx
  rw [eq] at one
  obtain ⟨j,hj⟩ := card_eq_one.mp one
  have iff (y) : y=j ↔ y∈S ∧ x≠y ∧ B.X y-B.X x=l*(B.Y y-B.Y x) := by
    rw [←mem_singleton,←hj,mem_erase]
    unfold T
    rw [mem_part,Board.proj,Board.proj,mul_sub]
    constructor
    · rintro ⟨ne,hy,h⟩
      exact ⟨hy,ne.symm,by linear_combination h⟩
    rintro ⟨hy,ne,h⟩
    exact ⟨ne.symm,hy,by linear_combination h⟩
  exact ⟨j,(iff _).mp rfl,fun y => (iff y).mpr⟩

#print axioms Board.vertical_pair

end Torus.Paired.Braid
