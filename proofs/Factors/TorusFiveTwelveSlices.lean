import TorusFiveSixFinal

/-! A hypothetical full set on 12 by 72 gives full sections in both components. -/
namespace Torus.Twelve
open Finset Tall
abbrev I := Fin 24
abbrev K := ZMod 3
abbrev H := ZMod 4
abbrev Par := ZMod 2

structure Board where
  f : I → Point
  cap : Cap 12 72 f

variable (B : Board)

def Board.r (i : I) : K := (B.f i).1
def Board.z (i : I) : K := (B.f i).2
def Board.par (i : I) : Par := (B.f i).2
def Board.X (i : I) : H := (B.f i).1
def Board.Y (i : I) : H := ↑((B.f i).2/2)

theorem Board.avoid {i j l : I} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (left : Line 4 8 (B.f i) (B.f j) (B.f l)) (right : Line 3 9 (B.f i) (B.f j) (B.f l)) : False :=
  B.cap _ _ _ ij il jl ((Torus.split (r:=4) (s:=8) (u:=3) (v:=9) (by decide) _ _ _).mpr ⟨left,right⟩)

theorem Board.vertical3 {i j l : I} (e : B.r j = B.r i) (f : B.r l = B.r i) :
    Line 3 9 (B.f i) (B.f j) (B.f l) := by
  have E := (ZMod.intCast_eq_intCast_iff _ _ 3).mp e
  have F := (ZMod.intCast_eq_intCast_iff _ _ 3).mp f
  refine ⟨(B.f j).2-(B.f i).2,(B.f l).2-(B.f i).2,0,1,?_,by simp,?_,by simp⟩
  · simpa using E.sub_right (B.f i).1
  simpa using F.sub_right (B.f i).1

theorem uniform_size {q t : ℕ} [NeZero q] (w : I → ZMod q) (e : q*t=24)
    (upper : ∀ a, (part univ w a).card ≤ t) (u : ZMod q) : (part univ w u).card = t := by
  have sum : ∑ a, (part univ w a).card = ∑ _ : ZMod q, t := by
    rw [Average.total]
    simp [I,e]
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => upper a)).mp sum u (mem_univ _)

theorem Board.section4 (a : K) :
    ∃ g : Fin 8 → I, Function.Injective g ∧ (∀ j, B.r (g j) = a) ∧ Cap 4 8 (fun j => B.f (g j)) := by
  let S (v : K) := part univ B.r v
  have cap (v : K) (n) (e : Fin n ≃ ↥(S v)) : Cap 4 8 (fun j => B.f (e j)) := by
    have rr (j) := (mem_part.mp (e j).property).2
    have inj : Function.Injective (fun j => (e j).val) := fun _ _ he => e.injective (Subtype.ext he)
    intro i j l ij il jl h
    exact B.avoid (inj.ne ij) (inj.ne il) (inj.ne jl) h
      (B.vertical3 ((rr j).trans (rr i).symm) ((rr l).trans (rr i).symm))
  have card : (S a).card = 8 :=
    uniform_size B.r (by decide) (fun v =>
      row_bound (by decide : 0 < 4) ⟨_,cap v _ (equivFin (S v)).symm⟩) a
  let e := (equivFinOfCardEq card).symm
  exact ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he),
    fun i => (mem_part.mp (e i).property).2,cap a _ e⟩

theorem Board.cross {i j : I} (r : B.r i = B.r j) (p : B.par i ≠ B.par j) :
    B.z i ≠ B.z j := by
  intro z
  have odd : ¬ (B.f i).2 ≡ (B.f j).2 [ZMOD (2:ℕ)] :=
    fun h => p ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  obtain ⟨c,hc⟩ := shift (a:=2) Nat.prime_two (by decide) odd (↑(B.f i).1) (↑(B.f j).1)
  let w (k : I) : H := (B.f k).1-c*↑(B.f k).2
  let S (v : H) := part univ w v
  have cap (v : H) (n) (e : Fin n ≃ ↥(S v)) : Cap 3 9 (fun j => B.f (e j)) := by
    have inj : Function.Injective (fun j => (e j).val) := fun _ _ he => e.injective (Subtype.ext he)
    intro u v' l uv ul vl h
    have line := tilt (n:=4) (b:=8) B.f univ 1 (by simp [Int.ModEq]) c v
    simp only [Int.ediv_one] at line
    exact B.avoid (inj.ne uv) (inj.ne ul) (inj.ne vl)
      (line _ (e u).property _ (e v').property _ (e l).property) h
  have card : (S (w i)).card = 6 :=
    uniform_size w (by decide) (fun v =>
      row_bound (by decide : 0 < 3) ⟨_,cap v _ (equivFin (S v)).symm⟩) (w i)
  let e := (equivFinOfCardEq card).symm
  have eq : w i = w j := hc
  obtain ⟨a,ha⟩ := e.surjective ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨b,hb⟩ := e.surjective ⟨j,mem_part.mpr ⟨mem_univ _,eq.symm⟩⟩
  have ia : (e a).val = i := congrArg Subtype.val ha
  have ib : (e b).val = j := congrArg Subtype.val hb
  have u := BinaryCases.Six.distinct (cap _ _ e) (show xy 3 (B.f (e a)) = xy 3 (B.f (e b)) by
    rw [ia,ib];exact Prod.ext r z)
  exact p (congrArg B.par (ia.symm.trans ((congrArg (fun x => (e x).val) u).trans ib)))

#print axioms Board.section4
#print axioms Board.cross
end Torus.Twelve
