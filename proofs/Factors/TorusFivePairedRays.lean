import TorusFivePairedBoard

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B : Board a p)

def short (a : ℕ) (D : Point) :=
  (∃ l ∈ range a, ∃ t ∈ units 2 (a+1), D=((t.val:ℤ),(2:ℤ)^(l+1))) ∨
    (∃ t ∈ nonunits 2 (a+1), D=(1,(2:ℤ)^a*t.val))

theorem mate {g : Ix 2 (a+1) → Point} {D : Point}
    (c : First (a:=a) g) (d : short a D) (u : Ix 2 (a+1)) :
    ∃! v, u≠v ∧ OnRay (W a) (H a) (g u) (g v) D := by
  have count : countRay g u D=1 := by
    rcases d with ⟨l,hl,t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact (tight c u).1 l hl t ht
    exact (tight c u).2 t ht
  unfold countRay mark at count
  rw [←card_filter] at count
  obtain ⟨v,hv⟩ := card_eq_one.mp count
  have label : v∈univ.filter (fun i => u≠i ∧ OnRay (W a) (H a) (g u) (g i) D) := by
    rw [hv];simp
  refine ⟨v,(mem_filter.mp label).2,?_⟩
  intro i hi
  exact mem_singleton.mp (hv ▸ (show i∈univ.filter (fun i => u≠i ∧
    OnRay (W a) (H a) (g u) (g i) D) from mem_filter.mpr ⟨mem_univ _,hi⟩))

noncomputable def Board.on (P D : Point) := univ.filter fun i => OnRay (W a) (H a) P (B.f i) D

theorem on_iff {m n : ℕ} {P Q R D : Point} (h : OnRay m n P Q D) :
    OnRay m n P R D ↔ OnRay m n Q R D := by
  obtain ⟨u,x,y⟩ := h
  constructor
  · rintro ⟨v,r,s⟩
    refine ⟨v-u,?_,?_⟩
    · simpa only [sub_sub_sub_cancel_right,sub_mul] using r.sub x
    simpa only [sub_sub_sub_cancel_right,sub_mul] using s.sub y
  rintro ⟨v,r,s⟩
  refine ⟨v+u,?_,?_⟩
  · simpa only [sub_add_sub_cancel,add_mul] using r.add x
  simpa only [sub_add_sub_cancel,add_mul] using s.add y

theorem Board.paired (odd : 2<p) (P : Point) {D : Point} (d : short a D) :
    regular (B.on P D) B.X B.Y := by
  intro i hi t
  let c := B.proj t i
  have fix (j) : j∈B.slice t c ↔ B.X j-B.X i=t*(B.Y j-B.Y i) := by
    rw [B.mem]
    dsimp only [c,Board.proj]
    rw [mul_sub]
    constructor <;> intro H <;> linear_combination H
  have through := (mem_filter.mp hi).2
  obtain ⟨e,he⟩ := B.section odd t c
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

theorem Board.twice (odd : 2<p) (P : Point) {D : Point} (d : short a D)
    (many : mixed (B.on P D) B.Y) :
    (B.on P D).card = 2*p ∧ ∀ i∈B.on P D, ((B.on P D).filter fun j => B.Y j=B.Y i).card=p :=
  size (B.paired odd P d) many

#print axioms Board.paired
#print axioms Board.twice
end Torus.Paired
