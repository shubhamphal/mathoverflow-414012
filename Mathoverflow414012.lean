module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Data.Sym.Sym2
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# When Is a Grothendieck Construction a Presheaf Category? (MathOverflow 414012)

We resolve MathOverflow question 414012 (Mike Shulman, January 17, 2022), giving a five-way
characterization of when `PresheafGrothendieck D` is equivalent to a small presheaf category
(`mathoverflow_414012`), extending the classification to strict fibrations, arbitrary bases,
essential strict-initial bifibrations, direct collages, and element extensions, disproving
cocontinuity sufficiency (`not_cocontinuous_implies_isPresheafCategory`), and proving sharp
independence (`sharp_independence_counterexamples`).
-/

@[expose] public section

namespace Mathoverflow414012

open CategoryTheory Limits Idempotents Opposite

universe u v u₁ v₁ u₂ v₂

private abbrev tF := @Cat.Hom.toFunctor
private abbrev tO {A B : Cat.{u, u}} (f : A ⟶ B) := f.toFunctor.obj
private abbrev tC := @Functor.toCatHom
private abbrev tM {A B : Cat.{u, u}} (f : A ⟶ B) := @f.toFunctor.map
private abbrev zC {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ B) := @F.map_comp
private abbrev zI {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ B) := F.map_id
private abbrev zN {A : Type*} [Category* A] {B : Type*} [Category* B] {F G : A ⥤ B}
 (α : F ⟶ G) := @α.naturality
private abbrev a4 := @CostructuredArrow
private abbrev a5 := @CostructuredArrow.mk
private abbrev a6 := @CostructuredArrow.homMk
private abbrev a7 := @CostructuredArrow.isoMk
private abbrev a8 := @CostructuredArrow.map
private abbrev a9 := @CostructuredArrow.hom_ext
private abbrev aa := @CostructuredArrow.w
private abbrev ab := @CostructuredArrow.map_id
private abbrev ac := @ConcreteCategory.congr_hom
private abbrev ad := @CategoryTheory.Functor.ext
private abbrev ae := @CategoryTheory.Functor.map_comp
private abbrev af := @CategoryTheory.Functor.map_id
private abbrev ag := @CategoryTheory.Functor.elementsMk
private abbrev ah := @CategoryTheory.Functor.whiskerLeft
private abbrev ai := @CategoryTheory.Functor.const
private abbrev aj := @NatTrans.ext
private abbrev ak := @NatTrans.congr_app
private abbrev al := @NatIso.ofComponents
private abbrev am := @TypeCat.ofHom
private abbrev ao := @Karoubi
private abbrev ap := @Karoubi.hom_ext
private abbrev aq := @IsIdempotentComplete
private abbrev ar := @SmallCategory
private abbrev au := @Category.id_comp
private abbrev av := @Category.comp_id
private abbrev aw := @Category.assoc
private abbrev ax := @Grothendieck
private abbrev ay := @Grothendieck.ext
private abbrev az := @Grothendieck.forget
private abbrev aA {C : Type*} [Category C] {F : C ⥤ Type*} (x y : F.Elements) (f : x.obj ⟶ y.obj) (hf : F.map f x.val = y.val) : x ⟶ y := ⟨f, hf⟩
private abbrev aB := @CategoryOfElements.π
private abbrev aC := @Over.OverMorphism.ext
private abbrev aD := @Over.homMk
private abbrev aE := @Over.w
private abbrev aF := @Comma.left
private abbrev aG := @yoneda
private abbrev aH := @Equiv.apply_symm_apply
private abbrev aI := @Equiv.symm_apply_apply
private abbrev aJ := @Equiv.toIso
private abbrev aK := @Adjunction.mkOfHomEquiv
private abbrev aL := @Quiver.Hom.unop_inj
private abbrev aM := @Quiver.Hom.op
private abbrev aN := @Discrete.functor
private abbrev aO := @Discrete.ext
private abbrev aP := Discrete
private abbrev aQ := @Cocone
private abbrev aR := @IsColimit
private abbrev aU := @IsTerminal
private abbrev aV := @IsInitial
private noncomputable abbrev aW := @colimit
private noncomputable abbrev aY := @colimit.ι
private noncomputable abbrev aZ := @colimit.desc
private abbrev b0 := @colimit.ι_desc
private abbrev b3 := @colimit.hom_ext
private abbrev b4 := @colimit.w
private abbrev b5 := @PreservesColimitsOfShape
private noncomputable abbrev b6 := @isColimitOfPreserves
private abbrev b7 := @Types.jointly_surjective
private abbrev b8 := @Types.FilteredColimit.isColimit_eq_iff
private abbrev b9 := WalkingCospan
private noncomputable abbrev ba := @IsFiltered.leftToMax
private noncomputable abbrev bb := @IsFiltered.rightToMax
private noncomputable abbrev bc := @IsFiltered.coeqHom
private abbrev bd := @IsFiltered.coeq_condition
private noncomputable abbrev bf := @IsFiltered.max
private noncomputable abbrev bg := @IsFiltered.coeq
private abbrev bh := @types_comp_apply
private noncomputable abbrev bi := @Classical.decEq
private abbrev bj := @inferInstance
private abbrev bk := @eqToHom_trans_assoc
private abbrev bl := @eqToHom_trans
private abbrev bm := @eqToHom_refl
private abbrev bn := @eqToHom_map
private abbrev bp := @eqToIso
private abbrev bq := @congrArg
private abbrev br := @congr_arg
private abbrev bs := @congrArg₂
private abbrev bt := @Subtype.ext
private abbrev bu := @Sigma.ext
private abbrev bv := @Prod.ext
private abbrev bw := @heq_of_eq
private abbrev bx := @eq_of_heq
private abbrev bz := @Quot.sound
private abbrev bA := @PEmpty.elim
private abbrev bB := @Subsingleton.elim
private abbrev bC := @False.elim
private abbrev bD := @Nonempty
private abbrev bE := @Function.Bijective
private abbrev bF := @Iso.refl
private abbrev bG := @PLift.down
private abbrev bH := @Finset.image
private abbrev bI := @Finite.of_fintype
private abbrev bJ := @Finite
private abbrev bK := DecidableEq
private abbrev bL := @Sym2.Rel
private abbrev bM := @evaluation
private abbrev bN := @Cat.ext
private abbrev bO := @Cat.of
private abbrev bP := @Sum.elim
private abbrev bQ := @Iso.inv_hom_id
private abbrev bS := @Iso.hom_inv_id_app
private abbrev bT := @Iso.inv_hom_id_app
private abbrev bU := @Adjunction.homEquiv_unit
private abbrev bV := @NatTrans.isIso_iff_isIso_app
private abbrev bW := @CategoryTheory.isIso_iff_bijective
private noncomputable abbrev bX := @CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
private abbrev bY := @IsTerminal.ofUniqueHom
private abbrev bZ := @Karoubi.p_comp
private abbrev c4 := @Karoubi.comp_p
private abbrev c5 := @Karoubi.Hom.f
private abbrev c6 := @Iso.hom_inv_id_assoc
private abbrev c7 := @Iso.hom_inv_id_app_assoc
private abbrev c8 := @CategoryTheory.Functor.map_comp_apply
private abbrev c9 := @eqToHom_comp_heq_iff

/-! ## Section 1. Bunge-Karoubi foundation for presheaf categories -/

/-- A locally `u`-small category `E` is a `u`-small presheaf category. -/
def IsPresheafCategory (E : Type u₁) [Category.{u} E] : Prop :=
  ∃ (K : Type u) (_ : SmallCategory K), Nonempty (E ≌ (Kᵒᵖ ⥤ Type u))

/-- An object `T` of a locally `u`-small category `E` is `u`-tiny (small-projective /
internally projective, also called an atom). -/
def IsTiny {E : Type u₁} [Category.{u} E] (T : E) : Prop :=
  PreservesColimitsOfSize.{u, u} (coyoneda.obj (op T))

/-- A `u`-small family `G : ι → E` is a conservative tiny generator. -/
def IsSmallTinyGenerator {E : Type u₁} [Category.{u} E] {ι : Type u} (G : ι → E) : Prop :=
  (∀ i : ι, IsTiny.{u} (G i)) ∧
    ∀ ⦃X Y : E⦄ (f : X ⟶ Y),
      (∀ i : ι, Function.Bijective (fun g : G i ⟶ X ↦ g ≫ f)) → IsIso f
private lemma cN {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g := by
 ext x; exact h x
private lemma cO {K : Type u} [Category.{v} K] (P : Kᵒᵖ ⥤ Type u)
 {a b c : K} (f : a ⟶ b) (g : b ⟶ c) (x : P.obj (op c)) :
 P.map (f ≫ g).op x = P.map f.op (P.map g.op x) :=
 ac (zC P g.op f.op) x
private lemma cQ {K : Type u} [Category.{v} K] (P : Kᵒᵖ ⥤ Type u)
 (a : K) (x : P.obj (op a)) : P.map (𝟙 a).op x = x :=
 ac (P.map_id (op a)) x
private lemma cR {K : Type u} [Category.{v} K] (P : Kᵒᵖ ⥤ Type u)
 {a b c : K} (e : a = b) (d : b = c) (x : P.obj (op c)) :
 P.map (eqToHom e).op (P.map (eqToHom d).op x) = P.map (eqToHom (e.trans d)).op x := by
 cases e; cases d; exact cQ P a (P.map (𝟙 a).op x)
private lemma cS {E : Type u₁} [Category.{u} E] {T S : E} (e : T ≅ S)
 (hT : IsTiny.{u} T) : IsTiny.{u} S :=
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op T)) := hT
 preservesColimits_of_natIso (coyoneda.mapIso e.op.symm)
private lemma cT {E : Type u₁} [Category.{u} E] {T S : E} (r : Retract T S)
 (y : IsTiny.{u} S) : IsTiny.{u} T := by
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op S)) := y
 refine ⟨fun {J _} => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩⟩
 refine (Types.isColimit_iff_coconeTypesIsColimit _).2 ⟨⟨?_, ?_⟩⟩
 · have l := ((Types.isColimit_iff_coconeTypesIsColimit _).1
    ⟨isColimitOfPreserves (coyoneda.obj (op S)) hc⟩).bijective
   let d : (F ⋙ coyoneda.obj (op T)).ColimitType → (F ⋙ coyoneda.obj (op S)).ColimitType :=
    Quot.lift (fun p => Quot.mk _ ⟨p.1, r.r ≫ p.2⟩) (fun a b ⟨w, hw⟩ =>
     bz ⟨w, by
      have hw' : b.2 = a.2 ≫ F.map w := hw
      exact (bq (r.r ≫ ·) hw').trans (aw r.r a.2 (F.map w)).symm⟩)
   let e : (F ⋙ coyoneda.obj (op S)).ColimitType → (F ⋙ coyoneda.obj (op T)).ColimitType :=
    Quot.lift (fun p => Quot.mk _ ⟨p.1, r.i ≫ p.2⟩) (fun a b ⟨w, hw⟩ =>
     bz ⟨w, by
      have hw' : b.2 = a.2 ≫ F.map w := hw
      exact (bq (r.i ≫ ·) hw').trans (aw r.i a.2 (F.map w)).symm⟩)
   have n : ∀ q, e (d q) = q := fun q => Quot.inductionOn q fun ⟨j, g⟩ => by
    dsimp [d, e]; rw [← aw, r.retract, au]
   intro o m hq
   suffices k : d o = d m by rw [← n o, k, n m]
   apply l.1
   revert m
   refine Quot.inductionOn o fun ⟨j₁, x⟩ m => Quot.inductionOn m fun ⟨s, t⟩ h => ?_
   have hg : x ≫ c.ι.app j₁ = t ≫ c.ι.app s := h
   change (r.r ≫ x) ≫ c.ι.app j₁ = (r.r ≫ t) ≫ c.ι.app s; rw [aw, aw, hg]
 · have l := isColimitOfPreserves (coyoneda.obj (op S)) hc; intro (g : T ⟶ c.pt)
   obtain ⟨j, f, hf⟩ := Types.jointly_surjective _ l (r.r ≫ g); refine ⟨Quot.mk _ ⟨j, r.i ≫ f⟩, ?_⟩
   have hf' : f ≫ c.ι.app j = r.r ≫ g := hf; change (r.i ≫ f) ≫ c.ι.app j = g
   rw [aw, hf', ← aw r.i r.r g, r.retract, au]
private lemma cU {E₁ : Type u₁} [Category.{u} E₁]
 {E₂ : Type u₂} [Category.{u} E₂] (b : E₁ ≌ E₂) {T : E₁} (hT : IsTiny.{u} T) :
 IsTiny.{u} (b.1.obj T) := by
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op T)) := hT
 let a : b.2 ⋙ coyoneda.obj (op T) ≅ coyoneda.obj (op (b.1.obj T)) := al
   (fun Y => (b.toAdjunction.homEquiv T Y).symm.toIso)
   (fun f => by
    ext g
    exact Adjunction.homEquiv_naturality_right_symm b.toAdjunction g f)
 exact preservesColimits_of_natIso a
private lemma cV {K : Type u} [ar K] (k : K) : IsTiny.{u} (yoneda.obj k) := by
 let a : (bM Kᵒᵖ (Type u)).obj (op k) ≅ coyoneda.obj (op (yoneda.obj k)) :=
  al (fun _ => yonedaEquiv.symm.toIso) (fun _ => by
   ext _; apply yonedaEquiv.injective
   simp [yonedaEquiv_apply])
 exact preservesColimits_of_natIso a
private def cW {K : Type u} [ar K] (P : Kᵒᵖ ⥤ Type u) : P.Elementsᵒᵖ ⥤ (Kᵒᵖ ⥤ Type u) :=
 (aB P).leftOp ⋙ aG
private def cX {K : Type u} [ar K] (P : Kᵒᵖ ⥤ Type u) : Cocone (cW P) where
 pt := P
 ι :=
  { app := fun z => yonedaEquiv.symm z.unop.2
    naturality := fun {z1 z2} w => yonedaEquiv.injective (by
     have a : yonedaEquiv (yoneda.map w.unop.1.unop ≫ yonedaEquiv.symm z2.unop.2) =
      P.map w.unop.1 z2.unop.2 := by
      change P.map (𝟙 z1.unop.1.unop ≫ w.unop.1.unop).op z2.unop.2 = P.map w.unop.1 z2.unop.2
      rw [au, Quiver.Hom.op_unop]
     change yonedaEquiv (yoneda.map w.unop.1.unop ≫ yonedaEquiv.symm z2.unop.2) =
      yonedaEquiv (yonedaEquiv.symm z1.unop.2 ≫ 𝟙 P)
     rw [av, aH, a, w.unop.2]) }
private def cY {K : Type u} [ar K] (P : Kᵒᵖ ⥤ Type u) : IsColimit (cX P) where
 desc s :=
  { app := fun k => am fun x =>
     (s.ι.app (op (ag P k x))).app k (𝟙 k.unop)
    naturality := fun {k1 k2} m => cN.{u} (fun x => by
     let a : ag P k1 x ⟶ ag P k2 (P.map m x) := ⟨m, rfl⟩
     have hw := ac (ak (s.w a.op) k2) (𝟙 k2.unop)
     have hw' : (s.ι.app (op (ag P k1 x))).app k2 m.unop =
      (s.ι.app (op (ag P k2 (P.map m x)))).app k2 (𝟙 k2.unop) :=
      (bq ((s.ι.app (op (ag P k1 x))).app k2) (au m.unop).symm).trans hw
     have b := ac ((s.ι.app (op (ag P k1 x))).naturality m) (𝟙 k1.unop)
     have hn' : (s.ι.app (op (ag P k1 x))).app k2 m.unop =
      s.pt.map m ((s.ι.app (op (ag P k1 x))).app k1 (𝟙 k1.unop)) :=
      (bq ((s.ι.app (op (ag P k1 x))).app k2) (av m.unop).symm).trans b
     exact hw'.symm.trans hn') }
 fac s z := aj (funext fun k => cN.{u} (fun f => by
  let a : z.unop ⟶ ag P k (P.map f.op z.unop.2) := ⟨f.op, rfl⟩
  have hw := ac (ak (s.w a.op) k) (𝟙 k.unop)
  exact hw.symm.trans (bq ((s.ι.app z).app k) (au f))))
 uniq s α hα := aj (funext fun k => cN.{u} (fun x => by
  have h := ac (ak (hα (op (ag P k x))) k) (𝟙 k.unop)
  change α.app k (P.map (𝟙 k.unop).op x) = _ at h
  rwa [op_id, ac (zI P k) x] at h))
private structure cZ {E : Type u₁} [Category.{u} E] {ι : Type u} (_G : ι → E) where
 idx : ι
private abbrev d3 {E : Type u₁} [Category.{u} E] {ι : Type u} (G : ι → E) : ar (cZ G) where
 Hom i j := G i.idx ⟶ G j.idx; id i := 𝟙 (G i.idx); comp f g := f ≫ g
private def d4 {E : Type u₁} [Category.{u} E] {K : Type u} [ar K]
 (A : K ⥤ E) : E ⥤ (Kᵒᵖ ⥤ Type u) where
 obj X := { obj := fun k => A.obj k.unop ⟶ X, map := fun m => am fun g => A.map m.unop ≫ g }
 map f := { app := fun _ => am fun g => g ≫ f }
private def d5 {E : Type u₁} [Category.{u} E] {K : Type u} [ar K]
 (A : K ⥤ E) {P : Kᵒᵖ ⥤ Type u} {X : E} (a : P ⟶ (d4 A).obj X) :
 Cocone ((aB P).leftOp ⋙ A) where
 pt := X
 ι :=
  { app := fun z => a.app z.unop.1 z.unop.2
    naturality := fun {z1 z2} w => by
     have b := ac (a.naturality w.unop.1) z2.unop.2
     exact (b.symm.trans (bq (a.app z1.unop.1) w.unop.2)).trans (av _).symm }
private noncomputable def d6 {E : Type u₁} [Category.{u} E]
 [HasColimitsOfSize.{u, u} E] {K : Type u} [ar K] (A : K ⥤ E)
 (P : Kᵒᵖ ⥤ Type u) (X : E) :
 (colimit ((aB P).leftOp ⋙ A) ⟶ X) ≃ (P ⟶ (d4 A).obj X) where
 toFun φ :=
  { app := fun k => am fun x =>
     colimit.ι ((aB P).leftOp ⋙ A) (op (P.elementsMk k x)) ≫ φ
    naturality := fun {k1 k2} m => cN.{u} (fun x => by
     let a : P.elementsMk k1 x ⟶ P.elementsMk k2 (P.map m x) := ⟨m, rfl⟩
     have hw : A.map m.unop ≫ colimit.ι ((aB P).leftOp ⋙ A) (op (P.elementsMk k1 x)) =
      colimit.ι ((aB P).leftOp ⋙ A) (op (P.elementsMk k2 (P.map m x))) :=
      colimit.w ((aB P).leftOp ⋙ A) a.op
     exact (bq (· ≫ φ) hw.symm).trans (aw (A.map m.unop) _ φ)) }
 invFun α := colimit.desc ((aB P).leftOp ⋙ A) (d5 A α)
 left_inv _ := colimit.hom_ext fun z => colimit.ι_desc (d5 A _) z
 right_inv α := aj (funext fun k => cN.{u} (fun x =>
  colimit.ι_desc (d5 A α) (op (P.elementsMk k x))))
private noncomputable def d7 {E : Type u₁} [Category.{u} E]
 [HasColimitsOfSize.{u, u} E] {K : Type u} [ar K] (A : K ⥤ E) :
 (Kᵒᵖ ⥤ Type u) ⥤ E where
 obj P := aW ((aB P).leftOp ⋙ A)
 map {P Q} α := (d6 A P _).symm (α ≫ d6 A Q _ (𝟙 _))
 map_id _ := by rw [au, aI]
 map_comp {P Q S} α β := b3 fun z => by
  have c := (b0 (d5 A ((α ≫ β) ≫ d6 A S _ (𝟙 _))) z).trans (av _)
  have b := (b0 (d5 A (α ≫ d6 A Q _ (𝟙 _))) z).trans (av _)
  have a := (b0 (d5 A (β ≫ d6 A S _ (𝟙 _)))
   (op (Q.elementsMk z.unop.1 (α.app z.unop.1 z.unop.2)))).trans (av _)
  exact c.trans (a.symm.trans ((bq (· ≫ _) b.symm).trans (aw _ _ _)))
private noncomputable def d8 {E : Type u₁} [Category.{u} E]
 [HasColimitsOfSize.{u, u} E] {K : Type u} [ar K] (A : K ⥤ E) :
 d7 A ⊣ d4 A :=
 aK
  { homEquiv := d6 A
    homEquiv_naturality_left_symm := fun {P' P _} α β => b3 fun z => by
     have c := b0 (d5 A (α ≫ β)) z; have b := (b0 (d5 A (α ≫ d6 A P _ (𝟙 _))) z).trans (av _)
     have a := b0 (d5 A β) (op (P.elementsMk z.unop.1 (α.app z.unop.1 z.unop.2)))
     exact c.trans (a.symm.trans ((bq (· ≫ _) b.symm).trans (aw _ _ _)))
    homEquiv_naturality_right := fun {_ _ _} φ g =>
     aj (funext fun _ => cN.{u} (fun _ => (aw _ φ g).symm)) }
private lemma d9 {E : Type u₁} [Category.{u} E]
 [HasColimitsOfSize.{u, u} E] {K : Type u} [ar K] (A : K ⥤ E)
 (c : A.FullyFaithful) (e : ∀ k : K, IsTiny.{u} (A.obj k))
 (h : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), (∀ k : K, bE (fun g : A.obj k ⟶ X => g ≫ f)) → IsIso f) :
 IsIso (d8 A).unit ∧ IsIso (d8 A).counit := by
 have d : ∀ P : Kᵒᵖ ⥤ Type u, IsIso ((d8 A).unit.app P) := fun P => by
  refine (bV _).2 fun k => ?_
  have _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op (A.obj k.unop))) := e k.unop
  let b := (aB P).leftOp ⋙ A
  let m := b6 (coyoneda.obj (op (A.obj k.unop)))
   (colimit.isColimit b)
  let n := b6 ((bM Kᵒᵖ (Type u)).obj k)
   (cY P)
  let j : b ⋙ coyoneda.obj (op (A.obj k.unop)) ≅
   cW P ⋙ (bM Kᵒᵖ (Type u)).obj k :=
   al (fun z => (c.homEquiv (X := k.unop) (Y := z.unop.1.unop)).symm.toIso)
    (fun w => cN.{u} (fun g => c.map_injective ((c.map_preimage _).trans
     ((bq (· ≫ A.map w.unop.1.unop) (c.map_preimage g).symm).trans (zC A _ _).symm))))
  let hcT' := (IsColimit.precomposeInvEquiv j _).symm m
  let a : P.obj k ≅ (A.obj k.unop ⟶ (d7 A).obj P) := n.coconePointUniqueUpToIso hcT'
  have l : ((d8 A).unit.app P).app k = a.hom := n.hom_ext fun z => cN.{u} (fun f => by
    have p : a.hom (P.map f.op z.unop.2) = A.map f ≫ aY b z :=
     ac (n.comp_coconePointUniqueUpToIso_hom hcT' z) f
    change ((d8 A).unit.app P).app k (P.map f.op z.unop.2) = a.hom (P.map f.op z.unop.2)
    rw [p, d8, Adjunction.mkOfHomEquiv_unit_app]
    let o : z.unop ⟶ P.elementsMk k (P.map f.op z.unop.2) := ⟨f.op, rfl⟩
    have hw : A.map f ≫ aY b z =
     aY b (op (P.elementsMk k (P.map f.op z.unop.2))) :=
     b4 b o.op
    exact (av _).trans hw.symm)
  exact l ▸ a.isIso_hom
 refine ⟨NatIso.isIso_of_isIso_app _, (bV _).2 fun X => ?_⟩
 have i := (d8 A).right_triangle_components X
 have _ : IsIso ((d8 A).unit.app ((d4 A).obj X)) := d _
 have _ : IsIso ((d8 A).unit.app _ ≫ (d4 A).map ((d8 A).counit.app X)) := i ▸ IsIso.id _
 have _ := IsIso.of_isIso_comp_left ((d8 A).unit.app _) ((d4 A).map ((d8 A).counit.app X))
 exact h _ fun k => (bW _).1 (bj : IsIso (((d4 A).map ((d8 A).counit.app X)).app (op k)))
private noncomputable def da {E : Type u₁} [Category.{u} E]
 [HasColimitsOfSize.{u, u} E] {K : Type u} [ar K] (A : K ⥤ E)
 (c : A.FullyFaithful) (a : ∀ k : K, IsTiny.{u} (A.obj k))
 (b : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), (∀ k : K, bE (fun g : A.obj k ⟶ X => g ≫ f)) → IsIso f) :
 E ≌ (Kᵒᵖ ⥤ Type u) :=
 have h := d9 A c a b; have _ := h.1; have _ := h.2
 (d8 A).toEquivalence.symm

/-- Bunge characterization. -/
theorem isPresheafCategory_iff_cocomplete_and_tinyGenerator
    (E : Type u₁) [Category.{u} E] :
    IsPresheafCategory.{u} E ↔
      HasColimitsOfSize.{u, u} E ∧
        ∃ (ι : Type u) (G : ι → E), IsSmallTinyGenerator.{u} G := by
 constructor
 · rintro ⟨K, _, ⟨a⟩⟩
   refine ⟨⟨fun _ _ => Adjunction.hasColimitsOfShape_of_equivalence a.1⟩,
    K, fun k => a.2.obj (yoneda.obj k),
    fun k => cU a.symm (cV k), ?_⟩
   intro X Y f h
   have _ : IsIso (a.1.map f) := by
    rw [bV]; intro k; rw [bW]
    let j : (a.2.obj (yoneda.obj k.unop) ⟶ X) ≃ (a.1.obj X).obj k :=
     (a.symm.toAdjunction.homEquiv (yoneda.obj k.unop) X).trans yonedaEquiv
    let n : (a.2.obj (yoneda.obj k.unop) ⟶ Y) ≃ (a.1.obj Y).obj k :=
     (a.symm.toAdjunction.homEquiv (yoneda.obj k.unop) Y).trans yonedaEquiv
    have e : (a.1.map f).app k ∘ j = n ∘ (fun g => g ≫ f) := by
     ext g; dsimp [j, n, yonedaEquiv]
     have m := Adjunction.homEquiv_naturality_right a.symm.toAdjunction g f
     exact (ac (ak m k) (𝟙 k.unop)).symm
    have m : bE ((a.1.map f).app k ∘ j) := by rw [e]; exact n.bijective.comp (h k.unop)
    exact (Function.Bijective.of_comp_iff ((a.1.map f).app k) j.bijective).1 m
   exact isIso_of_fully_faithful a.1 f
 · rintro ⟨_, ι, G, c, d⟩; let _ : ar (cZ G) := d3 G
   let b : cZ G ⥤ E := { obj := fun i => G i.idx, map := fun f => f }
   have l : b.FullyFaithful := { preimage := fun f => f }
   exact ⟨cZ G, d3 G, ⟨da b l (fun i => c i.idx) (fun _ _ f hf => d f fun i => hf ⟨i⟩)⟩⟩

/-- **Theorem 1(2a)**: a presheaf `P : Kᵒᵖ ⥤ Type u` on a `u`-small category `K` is `u`-tiny. -/
theorem presheaf_isTiny_iff_retract_yoneda {K : Type u} [SmallCategory K]
    (P : Kᵒᵖ ⥤ Type u) :
    IsTiny.{u} P ↔ ∃ k : K, Nonempty (Retract P (yoneda.obj k)) := by
 constructor
 · intro c; let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op P)) := c
   have b := b6 (coyoneda.obj (op P)) (cY P); obtain ⟨z, s, a⟩ := b7 _ b (𝟙 P)
   exact ⟨z.unop.1.unop, ⟨{ i := s, r := (cX P).ι.app z, retract := a }⟩⟩
 · rintro ⟨k, ⟨r⟩⟩; exact cT r (cV k)

private noncomputable def db {K : Type u} [ar K] : ao K ⥤ (Kᵒᵖ ⥤ Type u) where
 obj P :=
  { obj := fun k => { f : k.unop ⟶ P.X // f ≫ P.p = f }
    map := fun m => am fun g => ⟨m.unop ≫ g.1, by rw [aw, g.2]⟩
    map_id := fun _ => cN.{u} (fun g => bt (au g.1))
    map_comp := fun {_ _ _} _ _ =>
     cN.{u} (fun g => bt (aw _ _ g.1)) }
 map φ :=
  { app := fun _ => am fun g =>
     ⟨g.1 ≫ φ.f, by rw [aw, c4]⟩
    naturality := fun {_ _} _ =>
     cN.{u} (fun g => bt (aw _ g.1 _)) }
 map_id _ := aj (funext fun _ => cN.{u} (fun g => bt g.2))
 map_comp _ _ := aj (funext fun _ =>
  cN.{u} (fun g => bt (aw g.1 _ _).symm))
private noncomputable def dc {K : Type u} [ar K] : (db (K := K)).FullyFaithful where
 preimage {P Q} α :=
  { f := P.p ≫ (α.app (op P.X) ⟨P.p, P.idem⟩).1
    comm := by
     have a : (α.app (op P.X) ⟨P.p, P.idem⟩).1 ≫ Q.p = (α.app (op P.X) ⟨P.p, P.idem⟩).1 :=
      (α.app (op P.X) ⟨P.p, P.idem⟩).2
     simp only [← aw, P.idem]
     rw [aw, a] }
 map_preimage {P Q} α := aj (funext fun k => cN.{u} (fun g =>
  bt (by
   have hnat := (bq Subtype.val (ac (α.naturality g.1.op)
    (⟨P.p, P.idem⟩ : (db.obj P).obj (op P.X)))).symm
   change g.1 ≫ (α.app (op P.X) ⟨P.p, P.idem⟩).1 =
    (α.app k ⟨g.1 ≫ P.p, by rw [aw, P.idem]⟩).1 at hnat
   change g.1 ≫ P.p ≫ (α.app (op P.X) ⟨P.p, P.idem⟩).1 = (α.app k g).1; rw [← aw, g.2, hnat]
   exact bq (fun u : (db.obj P).obj k => (α.app k u).1) (bt g.2))))
 preimage_map {P Q} φ := ap _ _ (by
  change P.p ≫ P.p ≫ φ.f = φ.f
  rw [← aw, P.idem, bZ])
private lemma dd {K : Type u} [ar K] (P : ao K) : IsTiny.{u} (db.obj P) := cT
  { i :=
     { app := fun _ => am fun g => g.1, naturality := fun {_ _} _ => cN.{u} (fun _ => rfl) }
    r :=
     { app := fun _ => am fun f => ⟨f ≫ P.p, by rw [aw, P.idem]⟩
       naturality := fun {_ _} _ =>
        cN.{u} (fun _ => bt (aw _ _ _)) }
    retract := aj (funext fun _ =>
     cN.{u} (fun g => bt (by change g.1 ≫ P.p = g.1; exact g.2))) }
  (cV P.X)
private lemma de {K : Type u} [ar K] {F : Kᵒᵖ ⥤ Type u} (hF : IsTiny.{u} F) :
 ∃ P : ao K, bD (F ≅ db.obj P) := by
 obtain ⟨k, ⟨r⟩⟩ := (presheaf_isTiny_iff_retract_yoneda F).1 hF
 obtain ⟨e, h⟩ := yoneda.map_surjective (r.r ≫ r.i)
 have b : e ≫ e = e := yoneda.map_injective (by
  rw [ae, h, aw, ← aw r.i, r.retract, au])
 have a : ∀ (c : Kᵒᵖ) (f : c.unop ⟶ k), f ≫ e = r.i.app c (r.r.app c f) := fun c f => ac (ak h c) f
 have d : ∀ (c : Kᵒᵖ) (x : F.obj c), r.r.app c (r.i.app c x) = x := fun c x => ac (ak r.retract c) x
 refine ⟨⟨k, e, b⟩, ⟨al (fun c => aJ
   { toFun := fun x => ⟨r.i.app c x, (a c (r.i.app c x)).trans (bq (r.i.app c)
      (ac (ak r.retract c) x))⟩
     invFun := fun g => r.r.app c g.1, left_inv := fun x => ac (ak r.retract c) x
     right_inv := fun g => bt ((a c g.1).symm.trans g.2) })
  (fun m => cN.{u} (fun x => bt (by
   exact ac (r.i.naturality m) x)))⟩⟩
private lemma dg {K : Type u₁} [Category.{v₁} K] :
 aq (Kᵒᵖ ⥤ Type u) := by
 refine ⟨fun F e a => ?_⟩
 let S : Kᵒᵖ ⥤ Type u :=
  { obj := fun k => { x : F.obj k // e.app k x = x }
    map := fun m => am fun y => ⟨F.map m y.1, by
     have h := ac (zN e m) y.1; dsimp at h
     rw [h, y.2]⟩
    map_id := fun k =>
     cN.{u} (fun y => bt (ac (zI F k) y.1))
    map_comp := fun {_ _ _} m₁ m₂ => cN.{u} (fun y =>
     bt (ac (zC F m₁ m₂) y.1)) }
 refine ⟨S,
  { app := fun _ => am fun y => y.1, naturality := fun {_ _} _ => cN.{u} (fun _ => rfl) },
  { app := fun k => am fun x =>
     ⟨e.app k x, ac (ak a k) x⟩
    naturality := fun {_ _} m => cN.{u} (fun x => bt (by
     exact ac (zN e m) x)) },
  aj (funext fun _ => cN.{u} (fun y => bt y.2)),
  aj (funext fun _ => cN.{u} (fun _ => rfl))⟩

/-- **Theorem 1(2b)**: every `u`-small presheaf category `E` is idempotent-complete and admits
a `u`-small family of `u`-tiny objects representing every `u`-tiny object up to isomorphism. -/
theorem isPresheafCategory_tiny_small_skeleton {E : Type u₁} [Category.{u} E]
    (hE : IsPresheafCategory.{u} E) :
    IsIdempotentComplete E ∧
      ∃ (I : Type u) (T : I → E),
        (∀ i : I, IsTiny.{u} (T i)) ∧
          ∀ X : E, IsTiny.{u} X → ∃ i : I, Nonempty (X ≅ T i) := by
 obtain ⟨K, _, ⟨a⟩⟩ := hE
 have g : aq E := by
  have _ : aq (Kᵒᵖ ⥤ Type u) := dg; refine ⟨fun X e h => ?_⟩
  obtain ⟨S, i, p, d, c⟩ := IsIdempotentComplete.idempotents_split
   (a.1.obj X) (a.1.map e) (by rw [← ae, h])
  refine ⟨a.2.obj S, a.2.map i ≫ a.3.inv.app X, a.3.hom.app X ≫ a.2.map p, ?_, ?_⟩
  · rw [aw, ← aw (a.3.inv.app X), bT, au, ← ae, d, af]
  · have hnat : a.3.hom.app X ≫ a.2.map (a.1.map e) =
     e ≫ a.3.hom.app X := (a.3.hom.naturality e).symm
    rw [aw, ← aw (a.2.map p), ← ae, c, ← aw, hnat, aw, bS]; exact av e
 refine ⟨g, ao K, fun P => a.2.obj (db.obj P), fun P => cU a.symm (dd P), ?_⟩; intro X j
 obtain ⟨P, ⟨b⟩⟩ := de (cU a j); exact ⟨P, ⟨a.3.app X ≪≫ a.2.mapIso b⟩⟩

private noncomputable def dh (K : Type u) [ar K] : (Kᵒᵖ ⥤ Type u) ≌ ((ao K)ᵒᵖ ⥤ Type u) :=
 let c : (Kᵒᵖ ⥤ Type u) ⥤ ((ao K)ᵒᵖ ⥤ Type u) :=
  { obj := fun P =>
     { obj := fun Q => { x : P.obj (op Q.unop.X) // P.map Q.unop.p.op x = x }
       map := fun m => am fun y => ⟨P.map m.unop.f.op y.1, by
        rw [← c8, ← op_comp, bZ]⟩
       map_id := fun _ => cN.{u} (fun y => bt y.2)
       map_comp := fun {_ _ _} m₁ m₂ => cN.{u} (fun y => bt (by
        exact c8 P m₁.unop.f.op m₂.unop.f.op y.1)) }
    map := fun {P₁ P₂} a =>
     { app := fun Q => am fun y => ⟨a.app (op Q.unop.X) y.1, by
        have h := ac (a.naturality Q.unop.p.op) y.1; dsimp at h
        rw [← h, y.2]⟩
       naturality := fun {_ _} m => cN.{u} (fun y => bt (by
        exact ac (a.naturality m.unop.f.op) y.1)) }
    map_id := fun _ => rfl, map_comp := fun {_ _ _} _ _ => rfl }
 let b : ((ao K)ᵒᵖ ⥤ Type u) ⥤ (Kᵒᵖ ⥤ Type u) :=
  { obj := fun R =>
     { obj := fun k => R.obj (op ((toKaroubi K).obj k.unop))
       map := fun m => R.map ((toKaroubi K).map m.unop).op
       map_id := fun k => R.map_id (op ((toKaroubi K).obj k.unop))
       map_comp := fun {_ _ _} m₁ m₂ =>
        R.map_comp ((toKaroubi K).map m₁.unop).op ((toKaroubi K).map m₂.unop).op }
    map := fun a =>
     { app := fun k => a.app (op ((toKaroubi K).obj k.unop))
       naturality := fun {_ _} m => a.naturality ((toKaroubi K).map m.unop).op }
    map_id := fun _ => rfl, map_comp := fun {_ _ _} _ _ => rfl }
 CategoryTheory.Equivalence.mk c b (al (fun P => al (fun k => aJ
     { toFun := fun x => ⟨x, ac (P.map_id (op k.unop)) x⟩, invFun := fun y => y.1
       left_inv := fun _ => rfl
       right_inv := fun _ => bt rfl })
    (fun _ => cN.{u} (fun _ => bt rfl)))
   (fun _ => aj (funext fun _ => cN.{u} (fun _ => bt rfl))))
  (al (fun R => al (fun Q => aJ
     { toFun := fun y => R.map (Karoubi.decompId_i Q.unop).op y.1
       invFun := fun z => ⟨R.map (Karoubi.decompId_p Q.unop).op z, by
        change R.map ((toKaroubi K).map Q.unop.p).op (R.map (Karoubi.decompId_p Q.unop).op z) =
         R.map (Karoubi.decompId_p Q.unop).op z
        rw [← c8, ← op_comp, Karoubi.decomp_p, aw, ← Karoubi.decompId, av]⟩
       left_inv := fun y => bt (by
        change R.map (Karoubi.decompId_p Q.unop).op (R.map (Karoubi.decompId_i Q.unop).op y.1) = y.1
        rw [← c8, ← op_comp, ← Karoubi.decomp_p]
        exact y.2)
       right_inv := fun z => by
        change R.map (Karoubi.decompId_i Q.unop).op (R.map (Karoubi.decompId_p Q.unop).op z) = z
        rw [← c8, ← op_comp, ← Karoubi.decompId, op_id]
        exact ac (zI R Q) z })
    (fun m => cN.{u} (fun y => by
     change R.map (Karoubi.decompId_i _).op (R.map ((toKaroubi K).map m.unop.f).op y.1) =
      R.map m (R.map (Karoubi.decompId_i _).op y.1)
     have d : m = m.unop.op := rfl; rw [d, ← c8, ← c8, ← op_comp, ← op_comp]
     refine bq (fun u => R.map u.op y.1) (ap _ _ ?_); dsimp [Karoubi.decompId_i, toKaroubi]
     rw [bZ, c4])))
   (fun a => aj (funext fun Q => cN.{u} (fun y =>
    (ac (a.naturality (Karoubi.decompId_i Q.unop).op) y.1).symm))))

/-- Morita-Karoubi invariance. -/
theorem presheaf_equivalence_iff_karoubi_equivalence
    (K₁ K₂ : Type u) [SmallCategory K₁] [SmallCategory K₂] :
    Nonempty ((K₁ᵒᵖ ⥤ Type u) ≌ (K₂ᵒᵖ ⥤ Type u)) ↔
      Nonempty (Karoubi K₁ ≌ Karoubi K₂) := by
 constructor
 · rintro ⟨c⟩
   have b : ∀ P : ao K₁, ∃ Q : ao K₂,
     bD (c.1.obj (db.obj P) ≅ db.obj Q) :=
    fun P => de (cU c (dd P))
   let e : ao K₁ → ao K₂ := fun P => (b P).choose
   let a : ∀ P, c.1.obj (db.obj P) ≅ db.obj (e P) := fun P => Classical.choice (b P).choose_spec
   let F : ao K₁ ⥤ ao K₂ :=
    { obj := e, map := fun {P₁ P₂} m => dc.preimage ((a P₁).inv ≫ c.1.map (db.map m) ≫ (a P₂).hom)
      map_id := fun P => dc.map_injective (by simp)
      map_comp := fun {_ _ _} m₁ m₂ => dc.map_injective (by simp) }
   have d : F.FullyFaithful :=
    { preimage := fun {P₁ P₂} n => dc.preimage (c.1.preimage ((a P₁).hom ≫ db.map n ≫ (a P₂).inv))
      map_preimage := fun n => dc.map_injective (by simp [F])
      preimage_map := fun m => dc.map_injective (by
       apply c.1.map_injective
       simp [F]) }
   have _ : F.Full := d.full; have _ : F.Faithful := d.faithful
   have _ : F.EssSurj :=
    { mem_essImage := fun Q => by
       obtain ⟨P, ⟨g⟩⟩ := de (cU c.symm (dd Q))
       exact ⟨P, ⟨dc.preimageIso ((a P).symm ≪≫ c.1.mapIso g.symm ≪≫ c.4.app (db.obj Q))⟩⟩ }
   have _ : F.IsEquivalence := {}; exact ⟨F.asEquivalence⟩
 · rintro ⟨h⟩; exact ⟨(dh K₁).trans ((Equivalence.congrLeft h.op).trans (dh K₂).symm)⟩

/-! ## Section 2. Presheaf Grothendieck construction, collages, and `D`-generic tininess -/

/-- The Grothendieck construction of the contravariant presheaf-valued indexed category `X ↦
(D.obj X)ᵒᵖ ⥤ Type u`. -/
structure PresheafGrothendieck {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) where
  base : B
  fiber : (D.obj base)ᵒᵖ ⥤ Type u

/-- A morphism `(X, P) ⟶ (Y, Q)` in `PresheafGrothendieck D` consists of a base morphism `f : X
⟶ Y`. -/
structure PresheafGrothendieck.Hom {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
    (P Q : PresheafGrothendieck D) where
  base : P.base ⟶ Q.base
  fiber : P.fiber ⟶ (D.map base).toFunctor.op ⋙ Q.fiber

/-- Category structure on `PresheafGrothendieck D`. -/
instance instCategoryPresheafGrothendieck {B : Type u₁} [Category.{v₁} B]
    (D : B ⥤ Cat.{u, u}) : Category.{max v₁ u} (PresheafGrothendieck D) where
  Hom := PresheafGrothendieck.Hom
  id P :=
    { base := 𝟙 P.base
      fiber := eqToHom (congrArg (fun φ : D.obj P.base ⟶ D.obj P.base ↦
        φ.toFunctor.op ⋙ P.fiber) (D.map_id P.base).symm) }
  comp {P _ R} f g :=
    { base := f.base ≫ g.base
      fiber := f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
        eqToHom (congrArg (fun φ : D.obj P.base ⟶ D.obj R.base ↦
          φ.toFunctor.op ⋙ R.fiber) (D.map_comp f.base g.base).symm) }
  id_comp {P Q} f :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    (Category.id_comp f.base).rec (motive := fun b e ↦
      ∀ w, (eqToHom (congrArg (k P.fiber) (D.map_id P.base).symm) ≫
        Functor.whiskerLeft (D.map (𝟙 P.base)).toFunctor.op f.fiber ≫
        eqToHom (congrArg (k Q.fiber) (D.map_comp (𝟙 P.base) f.base).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk (𝟙 P.base ≫ f.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) f.fiber
      (((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        ((D.map_id P.base).symm.rec (motive := fun ψ (q : 𝟙 (D.obj P.base) = ψ) ↦
          ∀ p : k Q.fiber (ψ ≫ D.map f.base) = k Q.fiber (D.map f.base),
            eqToHom (congrArg (k P.fiber) q) ≫ Functor.whiskerLeft ψ.toFunctor.op f.fiber ≫
              eqToHom p = f.fiber)
          (fun _ ↦ NatTrans.ext rfl) _))
  comp_id {_ Q} f :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    (Category.comp_id f.base).rec (motive := fun b e ↦
      ∀ w, (f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
        (eqToHom (congrArg (k Q.fiber) (D.map_id Q.base).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (D.map_comp f.base (𝟙 Q.base)).symm)) ≫
        eqToHom (congrArg (k Q.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk (f.base ≫ 𝟙 Q.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) f.fiber
      (((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        ((D.map_id Q.base).symm.rec (motive := fun ψ (q : 𝟙 (D.obj Q.base) = ψ) ↦
          ∀ p : k Q.fiber (D.map f.base ≫ ψ) = k Q.fiber (D.map f.base),
            f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
              (eqToHom (congrArg (k Q.fiber) q)) ≫ eqToHom p = f.fiber)
          (fun _ ↦ NatTrans.ext rfl) _))
  assoc {P Q R S} f g h :=
    let k {X Y : Cat.{u, u}} (F : Yᵒᵖ ⥤ Type u) (φ : X ⟶ Y) := φ.toFunctor.op ⋙ F
    let ep : k S.fiber ((D.map f.base ≫ D.map g.base) ≫ D.map h.base) =
        k S.fiber (D.map (f.base ≫ g.base ≫ h.base)) :=
      congrArg (k S.fiber) ((congrArg (· ≫ D.map h.base) (D.map_comp f.base g.base).symm).trans
        ((D.map_comp (f.base ≫ g.base) h.base).symm.trans
          (congrArg D.map (Category.assoc f.base g.base h.base))))
    let s1 : ∀ (ψ : D.obj P.base ⟶ D.obj R.base) (q : D.map f.base ≫ D.map g.base = ψ)
        (p : k S.fiber (ψ ≫ D.map h.base) = k S.fiber (D.map (f.base ≫ g.base ≫ h.base))),
        (f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          eqToHom (congrArg (k R.fiber) q)) ≫
          Functor.whiskerLeft ψ.toFunctor.op h.fiber ≫ eqToHom p =
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          Functor.whiskerLeft (D.map f.base ≫ D.map g.base).toFunctor.op h.fiber ≫ eqToHom ep :=
      fun _ q ↦ q.rec (fun _ ↦ NatTrans.ext (funext fun x ↦
        ((Category.assoc _ _ _).trans (congrArg (f.fiber.app x ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (g.fiber.app _ ≫ ·) (Category.id_comp _)))))))
    let s2 : ∀ (χ : D.obj Q.base ⟶ D.obj S.base) (r : D.map g.base ≫ D.map h.base = χ)
        (p : k S.fiber (D.map f.base ≫ χ) = k S.fiber (D.map (f.base ≫ g.base ≫ h.base))),
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op
          (g.fiber ≫ Functor.whiskerLeft (D.map g.base).toFunctor.op h.fiber ≫
            eqToHom (congrArg (k S.fiber) r)) ≫ eqToHom p =
        f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
          Functor.whiskerLeft (D.map f.base ≫ D.map g.base).toFunctor.op h.fiber ≫ eqToHom ep :=
      fun _ r ↦ r.rec (fun _ ↦ NatTrans.ext (funext fun x ↦
        congrArg (f.fiber.app x ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (g.fiber.app _ ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (h.fiber.app _ ≫ ·) (Category.id_comp _)))))))
    (Category.assoc f.base g.base h.base).rec (motive := fun b e ↦
      ∀ w, ((f.fiber ≫ Functor.whiskerLeft (D.map f.base).toFunctor.op g.fiber ≫
        eqToHom (congrArg (k R.fiber) (D.map_comp f.base g.base).symm)) ≫
        Functor.whiskerLeft (D.map (f.base ≫ g.base)).toFunctor.op h.fiber ≫
        eqToHom (congrArg (k S.fiber) (D.map_comp (f.base ≫ g.base) h.base).symm)) ≫
        eqToHom (congrArg (k S.fiber) (congrArg D.map e)) = w →
      PresheafGrothendieck.Hom.mk ((f.base ≫ g.base) ≫ h.base) _ = ⟨b, w⟩)
      (fun _ hw ↦ congrArg _ ((Category.comp_id _).symm.trans hw)) _
      ((((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (eqToHom_trans _ _))))).trans
        (s1 _ (D.map_comp f.base g.base).symm _)).trans
        (s2 _ (D.map_comp g.base h.base).symm
          (congrArg (k S.fiber) (D.map_comp f.base (g.base ≫ h.base)).symm)).symm)

/-- The canonical projection functor `PresheafGrothendieck D ⥤ B`. -/
def PresheafGrothendieck.proj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) :
    PresheafGrothendieck D ⥤ B where
  obj P := P.base
  map f := f.base

/-- An equivalence `Φ : E₁ ≌ E₂` between categories equipped with projections `p₁ : E₁ ⥤ B` and
`p₂ : E₂ ⥤ B` is a fibred equivalence over `B`. -/
def IsFibredEquivalence {B : Type u₁} [Category.{v₁} B]
    {E₁ : Type u₂} [Category.{v₂} E₁] {E₂ : Type u} [Category.{v} E₂]
    (p₁ : E₁ ⥤ B) (p₂ : E₂ ⥤ B) (Φ : E₁ ≌ E₂) : Prop :=
  Nonempty (Φ.functor ⋙ p₂ ≅ p₁)

private abbrev ca := @PresheafGrothendieck.proj
private abbrev cb := @PresheafGrothendieck.Hom.base
private abbrev cc := @PresheafGrothendieck
private abbrev cd := @IsFibredEquivalence
private lemma di {A E : Cat.{u, u}} {b c : A ⟶ E} (h : b = c) (R : Eᵒᵖ ⥤ Type u) (a : A)
 (z : R.obj (op (b.toFunctor.obj a))) :
 (eqToHom (bq (fun d : A ⟶ E => d.toFunctor.op ⋙ R) h)).app (op a) z =
  R.map (eqToHom (bq (fun d : A ⟶ E => d.toFunctor.obj a) h.symm)).op z := by
 cases h; simp
private lemma dk {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 {X Y : B} {b₁ b₂ : X ⟶ Y} (hb : b₁ = b₂) (R : (D.obj Y)ᵒᵖ ⥤ Type u) (a : D.obj X)
 (z : R.obj (op (tO (D.map b₁) a))) :
 (eqToHom (bq (fun b : X ⟶ Y => (tF (D.map b)).op ⋙ R) hb)).app (op a) z =
  R.map (eqToHom (bq (fun b : X ⟶ Y => tO (D.map b) a) hb.symm)).op z := by
 cases hb; simp
private lemma dl {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 {P Q : cc D} {f g : P ⟶ Q} (hb : f.1 = g.1)
 (hf : ∀ (d : D.obj P.1) (x : P.2.obj (op d)),
  Q.2.map (eqToHom (bq (fun b => tO (D.map b) d) hb.symm)).op
   (f.2.app (op d) x) = g.2.app (op d) x) : f = g := by
 rcases f with ⟨fb, ff⟩; rcases g with ⟨gb, gf⟩; dsimp at hb hf; subst hb; congr 1; ext d x
 simpa using hf d.unop x
private lemma dm {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 {P Q : cc D} {f g : P ⟶ Q} (h : f = g)
 (d : D.obj P.1) (x : P.2.obj (op d)) :
 Q.2.map (eqToHom (bq (fun b => tO (D.map b) d) (bq cb h).symm)).op
  (f.2.app (op d) x) = g.2.app (op d) x := by
 subst h; simp
private lemma dn {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 (P : cc D) (d : D.obj P.1) (x : P.2.obj (op d)) :
 (𝟙 P : P ⟶ P).2.app (op d) x = P.2.map (eqToHom (bq (fun a : D.obj P.1 ⟶ D.obj P.1 =>
   a.toFunctor.obj d) (zI D P.1))).op x :=
 di (zI D P.1).symm P.2 d x
private lemma dp {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 {P Q R : cc D} (f : P ⟶ Q) (g : Q ⟶ R)
 (d : D.obj P.1) (x : P.2.obj (op d)) :
 (f ≫ g).2.app (op d) x = R.2.map (eqToHom (bq (fun a : D.obj P.1 ⟶ D.obj R.1 =>
   a.toFunctor.obj d) (zC D f.1 g.1))).op
   (g.2.app (op (tO (D.map f.1) d)) (f.2.app (op d) x)) :=
 di (zC D f.1 g.1).symm R.2 d (g.2.app (op (tO (D.map f.1) d)) (f.2.app (op d) x))
private lemma dq {A : Cat.{u, u}} {b : A ⟶ A} (h : b = 𝟙 A) {x y : A} (m : x ⟶ y) :
 b.toFunctor.map m ≫ eqToHom (bq (fun a : A ⟶ A => a.toFunctor.obj y) h) =
  eqToHom (bq (fun a : A ⟶ A => a.toFunctor.obj x) h) ≫ m := by
 subst h; simp
private lemma dr {A E : Cat.{u, u}} {b a : A ⟶ E} (h : b = a) {x y : A} (m : x ⟶ y) :
 b.toFunctor.map m ≫ eqToHom (bq (fun c : A ⟶ E => c.toFunctor.obj y) h) =
  eqToHom (bq (fun c : A ⟶ E => c.toFunctor.obj x) h) ≫ a.toFunctor.map m := by
 subst h; simp
private def ds {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}} {P Q : cc D} (b : P.1 ≅ Q.1)
 (d : P.2 ≅ (tF (D.map b.hom)).op ⋙ Q.2)
 (a : D.map b.inv ≫ D.map b.hom = 𝟙 (D.obj Q.1)) :
 Q.2 ⟶ (tF (D.map b.inv)).op ⋙ P.2 where
 app e := am fun y =>
  d.inv.app (op (tO (D.map b.inv) e.unop))
   (Q.2.map (eqToHom (bq (fun c => c.toFunctor.obj e.unop) a)).op y)
 naturality {e1 e2} m := cN.{u} (fun y => by
  have hnat : d.inv.app (op (tO (D.map b.inv) e2.unop))
   (Q.2.map (tM (D.map b.hom) (tM (D.map b.inv) m.unop)).op
    (Q.2.map (eqToHom (bq (fun c => c.toFunctor.obj e1.unop) a)).op y)) =
   P.2.map (tM (D.map b.inv) m.unop).op (d.inv.app (op (tO (D.map b.inv) e1.unop))
     (Q.2.map (eqToHom (bq (fun c => c.toFunctor.obj e1.unop) a)).op y)) :=
   ac (d.inv.naturality (tM (D.map b.inv) m.unop).op) _
  refine (bq (d.inv.app _) ?_).trans hnat
  have h := (c8 Q.2 m.unop.op (eqToHom (bq (fun c => c.toFunctor.obj e2.unop) a)).op y).symm
  have g := (c8 Q.2 (eqToHom (bq (fun c => c.toFunctor.obj e1.unop) a)).op
   (tM (D.map b.hom) (tM (D.map b.inv) m.unop)).op y).symm
  exact h.trans ((bq (fun k => Q.2.map k.op y) (dq a m.unop).symm).trans g.symm))
private def dt {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}} {P Q : cc D} (a : P.1 ≅ Q.1)
 (c : P.2 ≅ (tF (D.map a.hom)).op ⋙ Q.2) : P ≅ Q :=
 have b : D.map a.inv ≫ D.map a.hom = 𝟙 (D.obj Q.1) :=
  (zC D a.inv a.hom).symm.trans ((bq D.map a.inv_hom_id).trans (zI D Q.1))
 { hom := ⟨a.hom, c.hom⟩, inv := ⟨a.inv, ds a c b⟩
   hom_inv_id := dl a.hom_inv_id fun d x => by
    rw [dp, dn]
    have j : D.map a.hom ≫ D.map a.inv = 𝟙 (D.obj P.1) := by
     rw [← D.map_comp, a.hom_inv_id, D.map_id]
    have h : tO (D.map a.inv) (tO (D.map a.hom) d) = d := bq (fun i => i.toFunctor.obj d) j
    have l : c.inv.app (op (tO (D.map a.inv) (tO (D.map a.hom) d)))
     (Q.2.map ((tF (D.map a.hom)).map (eqToHom h)).op (c.hom.app (op d) x)) =
     P.2.map (eqToHom h).op (c.inv.app (op d) (c.hom.app (op d) x)) :=
     ac (c.inv.naturality (eqToHom h).op) (c.hom.app (op d) x)
    have k : c.inv.app (op d) (c.hom.app (op d) x) = x := ac (ak c.hom_inv_id (op d)) x
    have g : (ds a c b).app (op (tO (D.map a.hom) d))
     (c.hom.app (op d) x) = P.2.map (eqToHom h).op x := by
     dsimp [ds]; rw [← k, ← l]; congr 3; rw [bn]
    rw [g]; exact (bq _ (cR P.2 _ h x)).trans (cR P.2 _ _ x)
   inv_hom_id := dl a.inv_hom_id fun e y => by
    rw [dp, dn]
    have k : c.hom.app (op (tO (D.map a.inv) e)) ((ds a c b).app (op e) y) =
     Q.2.map (eqToHom (bq (fun i => i.toFunctor.obj e) b)).op y :=
     ac (ak c.inv_hom_id (op (tO (D.map a.inv) e))) _
    rw [k]
    exact (bq _ (cR Q.2 _ _ y)).trans (cR Q.2 _ _ y) }

/-- The collage (cograph / lax colimit) of a functor `π : I ⥤ (Cᵒᵖ ⥤ Type u)` between `u`-small
categories: its objects are `C ⊕ I`. -/
structure Collage (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (_π : I ⥤ (Cᵒᵖ ⥤ Type u)) where
  val : C ⊕ I

/-- Morphisms in `Collage C π`: morphisms of `C`, morphisms of `I`, and heteromorphisms `s :
(π.obj i).obj (op c)` from `inl c` to `inr i`. -/
inductive Collage.Hom {C : Type u} [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : Collage C π → Collage C π → Type u
  | inl {c₁ c₂ : C} (f : c₁ ⟶ c₂) : Collage.Hom π ⟨Sum.inl c₁⟩ ⟨Sum.inl c₂⟩
  | het {c : C} {i : I} (s : (π.obj i).obj (op c)) : Collage.Hom π ⟨Sum.inl c⟩ ⟨Sum.inr i⟩
  | inr {i₁ i₂ : I} (m : i₁ ⟶ i₂) : Collage.Hom π ⟨Sum.inr i₁⟩ ⟨Sum.inr i₂⟩

/-- Small category structure on `Collage C π`. -/
instance instSmallCategoryCollage (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : SmallCategory (Collage C π) where
  Hom := Collage.Hom π
  id
    | ⟨Sum.inl c⟩ => .inl (𝟙 c)
    | ⟨Sum.inr i⟩ => .inr (𝟙 i)
  comp
    | .inl f, .inl g => .inl (f ≫ g)
    | .inl f, .het s => .het ((π.obj _).map f.op s)
    | .het s, .inr m => .het ((π.map m).app _ s)
    | .inr m, .inr n => .inr (m ≫ n)
  id_comp
    | .inl f => congrArg Collage.Hom.inl (Category.id_comp f)
    | .het s => congrArg Collage.Hom.het (ConcreteCategory.congr_hom ((π.obj _).map_id _) s)
    | .inr m => congrArg Collage.Hom.inr (Category.id_comp m)
  comp_id
    | .inl f => congrArg Collage.Hom.inl (Category.comp_id f)
    | .het s => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom (NatTrans.congr_app (π.map_id _) _) s)
    | .inr m => congrArg Collage.Hom.inr (Category.comp_id m)
  assoc
    | .inl f, .inl g, .inl h => congrArg Collage.Hom.inl (Category.assoc f g h)
    | .inl f, .inl g, .het s => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom ((π.obj _).map_comp g.op f.op) s)
    | .inl f, .het s, .inr m => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom ((π.map m).naturality f.op) s)
    | .het s, .inr m, .inr n => congrArg Collage.Hom.het
        (ConcreteCategory.congr_hom (NatTrans.congr_app (π.map_comp m n) _) s).symm
    | .inr m, .inr n, .inr k => congrArg Collage.Hom.inr (Category.assoc m n k)

/-- The full cosieve inclusion `C ⥤ Collage C π`. -/
def collageInl (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : C ⥤ Collage C π where
  obj c := ⟨Sum.inl c⟩
  map f := Collage.Hom.inl f

/-- Restriction of presheaves on `Collage C π` along the full inclusion `collageInl C π`. -/
def collageRestrict (C : Type u) [SmallCategory C] {I : Type u} [SmallCategory I]
    (π : I ⥤ (Cᵒᵖ ⥤ Type u)) : ((Collage C π)ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ (Type u)).obj (collageInl C π).op

private abbrev ce := @collageRestrict
private abbrev cf := @Collage
private lemma du {B : Type u₁} [Category.{u} B] {I : Type u} [ar I] {π : I ⥤ B} {X : B}
 {a₁ a₂ : a4 π X} (h : a₁ = a₂) :
 (eqToHom h).1 = eqToHom (bq aF h) := by
 cases h; rfl

/-- The canonical displayed-familial diagram `B ⥤ Cat.{u, u}`. -/
def displayedFamilial {B : Type u₁} [Category.{u} B] {I : Type u} [SmallCategory I]
    (π : I ⥤ B) : B ⥤ Cat.{u, u} where
  obj X := Cat.of (CostructuredArrow π X)
  map f := (CostructuredArrow.map f).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ CostructuredArrow.map_id)
    (fun a₁ a₂ m ↦ CostructuredArrow.hom_ext _ _
      ((Category.id_comp m.left).symm.trans
        ((congrArg (· ≫ m.left)
          (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (𝟙 _)).obj a₁ = b) ↦
            (eqToHom hb).left = eqToHom (congrArg Comma.left hb)) rfl
            (CostructuredArrow.map_id (f := a₁))).symm).trans
          ((Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (𝟙 _)).obj a₂ = b) ↦
                (eqToHom hb.symm).left = eqToHom (congrArg Comma.left hb.symm)) rfl
                (CostructuredArrow.map_id (f := a₂))).symm).trans
              (Category.assoc _ _ _)))))))
  map_comp f g := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ CostructuredArrow.map_comp)
    (fun a₁ a₂ m ↦ CostructuredArrow.hom_ext _ _
      ((Category.id_comp m.left).symm.trans
        ((congrArg (· ≫ m.left)
          (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (f ≫ g)).obj a₁ = b) ↦
            (eqToHom hb).left = eqToHom (congrArg Comma.left hb)) rfl
            (CostructuredArrow.map_comp (f := f) (f' := g) (h := a₁))).symm).trans
          ((Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              (Eq.rec (motive := fun b (hb : (CostructuredArrow.map (f ≫ g)).obj a₂ = b) ↦
                (eqToHom hb.symm).left = eqToHom (congrArg Comma.left hb.symm)) rfl
                (CostructuredArrow.map_comp (f := f) (f' := g) (h := a₂))).symm).trans
              (Category.assoc _ _ _)))))))

private abbrev cg := @displayedFamilial

/-- The endofunctor on `Cat.{u, u}` sending each small category to its Karoubi envelope. -/
def karoubiCatFunctor : Cat.{u, u} ⥤ Cat.{u, u} where
  obj A := Cat.of (Karoubi A)
  map F :=
    ({ obj := fun P ↦
         ⟨F.toFunctor.obj P.X, F.toFunctor.map P.p,
           (F.toFunctor.map_comp P.p P.p).symm.trans (congrArg F.toFunctor.map P.idem)⟩
       map := fun {P Q} φ ↦
         ⟨F.toFunctor.map φ.f,
           ((congrArg (F.toFunctor.map P.p ≫ ·) (F.toFunctor.map_comp φ.f Q.p).symm).trans
             (F.toFunctor.map_comp P.p (φ.f ≫ Q.p)).symm).trans
             (congrArg F.toFunctor.map φ.comm)⟩
       map_id := fun _ ↦ rfl
       map_comp := fun {_ _ _} φ ψ ↦
         Karoubi.hom_ext _ _ (F.toFunctor.map_comp φ.f ψ.f) } :
      Karoubi _ ⥤ Karoubi _).toCatHom

private abbrev ch := @karoubiCatFunctor

/-- The empty-fiber section object `(X, ∅)` of `PresheafGrothendieck D`. -/
def emptyFiberObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) :
    PresheafGrothendieck D :=
  ⟨X, (Functor.const (D.obj X)ᵒᵖ).obj PEmpty⟩

/-- The terminal-fiber section object `(X, 1)` of `PresheafGrothendieck D`. -/
def unitFiberObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) :
    PresheafGrothendieck D :=
  ⟨X, (Functor.const (D.obj X)ᵒᵖ).obj PUnit⟩

/-- The fiber-representable object `(X, yoneda.obj d)` of `PresheafGrothendieck D`. -/
def fiberYonedaObj {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) (X : B) (d : D.obj X) :
    PresheafGrothendieck D :=
  ⟨X, yoneda.obj d⟩

/-- The canonical `D`-genericity comparison map. -/
def genericComparison {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u})
    {X₀ W Y : B} (d₀ : D.obj X₀) (g : W ⟶ Y) (e : D.obj W)
    (p : (u : X₀ ⟶ W) × ((D.map u).toFunctor.obj d₀ ⟶ e)) :
    (f : X₀ ⟶ Y) × ((D.map f).toFunctor.obj d₀ ⟶ (D.map g).toFunctor.obj e) :=
  ⟨p.1 ≫ g,
    eqToHom (congrArg (fun φ : D.obj X₀ ⟶ D.obj Y ↦ φ.toFunctor.obj d₀)
      (D.map_comp p.1 g)) ≫ (D.map g).toFunctor.map p.2⟩

/-- A pair `(X₀, d₀)` with `d₀ : D.obj X₀` is a `D`-generic element. -/
def IsGenericElement {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    (X₀ : B) (d₀ : D.obj X₀) : Prop :=
  ∀ ⦃W Y : B⦄ (g : W ⟶ Y) (e : D.obj W),
    Function.Bijective (genericComparison D d₀ g e)

private abbrev ci := @emptyFiberObj
private abbrev cj := @fiberYonedaObj
private abbrev ck := @IsGenericElement
private lemma dv {B : Type u₁} [Category.{u} B] {I : Type u} [ar I] {π : I ⥤ B} {X : B}
 (F : (a4 π X)ᵒᵖ ⥤ Type u) {i : I} {b a : π.obj i ⟶ X}
 (h : b = a) (s : F.obj (op (a5 a))) :
 HEq (F.map (eqToHom (bq a5 h)).op s) s := by
 subst h; simp
private lemma dw {B : Type u₁} [Category.{u} B] {I : Type u} [ar I] {π : I ⥤ B} {X : B}
 {i : I} {b a : π.obj i ⟶ X} (h : b = a)
 (m : a5 b ⟶ a5 a) (c : m.1 = 𝟙 i) :
 m = eqToHom (bq a5 h) := by
 subst h; ext; exact c
private def dx {C : Type u} [ar C] {I : Type u} [ar I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) (P : cc (cg π)) :
 (cf C π)ᵒᵖ ⥤ Type u where
 obj x := match x.unop with
  | ⟨Sum.inl c⟩ => P.1.obj (op c)
  | ⟨Sum.inr i⟩ => (f : π.obj i ⟶ P.1) × P.2.obj (op (a5 f))
 map {x y} m := match x, y, m with
  | ⟨⟨Sum.inl _⟩⟩, ⟨⟨Sum.inl _⟩⟩, ⟨.inl f⟩ => am fun z => P.1.map f.op z
  | ⟨⟨Sum.inr _⟩⟩, ⟨⟨Sum.inl c⟩⟩, ⟨.het s⟩ => am fun p => p.1.app (op c) s
  | ⟨⟨Sum.inr _⟩⟩, ⟨⟨Sum.inr _⟩⟩, ⟨.inr n⟩ => am fun p =>
   ⟨π.map n ≫ p.1, P.2.map (a6 n rfl : a5 (π.map n ≫ p.1) ⟶ a5 p.1).op p.2⟩
 map_id x := by
  rcases x with ⟨⟨c | i⟩⟩
  · exact P.1.map_id (op c)
  · refine cN.{u} (fun ⟨f, s⟩ => ?_)
    have j : π.map (𝟙 i) ≫ f = f := by simp
    let k : a5 (π.map (𝟙 i) ≫ f) ⟶ a5 f := a6 (𝟙 i) rfl; refine bu j ?_
    change HEq (P.2.map k.op s) s; rw [dw j k rfl]; exact dv P.2 j s
 map_comp {x y z} m₁ m₂ := by
  rcases x with ⟨⟨cx | ix⟩⟩ <;> rcases y with ⟨⟨cy | iy⟩⟩ <;>
   rcases z with ⟨⟨cz | iz⟩⟩ <;> rcases m₁ with ⟨m₁⟩ <;> rcases m₂ with ⟨m₂⟩ <;>
   cases m₁ <;> cases m₂
  · exact P.1.map_comp _ _
  · exact cN.{u} (fun ⟨f, _⟩ => ac (zN f _) _)
  · rfl
  · rename_i n1 n2; refine cN.{u} (fun ⟨f, s⟩ => ?_)
    have a : π.map (n2 ≫ n1) ≫ f = π.map n2 ≫ π.map n1 ≫ f := by simp
    let b : a5 (π.map (n2 ≫ n1) ≫ f) ⟶ a5 f := a6 (n2 ≫ n1) rfl
    let g : a5 (π.map n2 ≫ π.map n1 ≫ f) ⟶
     a5 (π.map n1 ≫ f) := a6 n2 rfl
    let h : a5 (π.map n1 ≫ f) ⟶ a5 f := a6 n1 rfl
    have e : b = eqToHom (bq a5 a) ≫ g ≫ h := by
     ext
     simp only [b, g, h, CostructuredArrow.comp_left, CostructuredArrow.homMk_left, du, bm, au]
    refine bu a ?_
    have d : P.2.map b.op s = P.2.map (eqToHom (bq a5 a)).op (P.2.map g.op (P.2.map h.op s)) := by
     rw [e]; exact (cO P.2 _ _ s).trans (bq _ (cO P.2 _ _ s))
    exact (bw d).trans (dv P.2 a (P.2.map g.op (P.2.map h.op s)))
private def dy {C : Type u} [ar C] {I : Type u} [ar I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) :
 cc (cg π) ⥤ ((cf C π)ᵒᵖ ⥤ Type u) where
 obj P := dx π P
 map {P Q} φ :=
  { app := fun x =>
     match x with
     | ⟨⟨Sum.inl c⟩⟩ => (φ.1.app (op c) : P.1.obj (op c) ⟶ Q.1.obj (op c))
     | ⟨⟨Sum.inr i⟩⟩ => am (fun (p : (f : π.obj i ⟶ P.1) × P.2.obj (op (a5 f))) =>
       (⟨p.1 ≫ φ.1, φ.2.app (op (a5 p.1)) p.2⟩ : (f : π.obj i ⟶ Q.1) × Q.2.obj (op (a5 f))))
    naturality := fun {x y} m => by
     rcases x with ⟨⟨cx | ix⟩⟩ <;> rcases y with ⟨⟨cy | iy⟩⟩ <;>
      rcases m with ⟨m⟩ <;> cases m
     · exact φ.1.naturality _
     · rfl
     · rename_i n0; refine cN.{u} (fun p => ?_); rcases p with ⟨f, s⟩
       have a : (π.map n0 ≫ f) ≫ φ.1 = π.map n0 ≫ f ≫ φ.1 := aw _ _ _
       let b : a5 (π.map n0 ≫ f) ⟶ a5 f := a6 n0 rfl
       let g : a5 (π.map n0 ≫ f ≫ φ.1) ⟶
        a5 (f ≫ φ.1) := a6 n0 rfl
       have d : (a8 φ.1).map b =
        eqToHom (bq a5 a) ≫ g :=
        a9 _ _ (by
         simp [b, g])
       have hnat : φ.2.app (op (a5 (π.map n0 ≫ f))) (P.2.map b.op s) =
        Q.2.map (eqToHom (bq a5 a)).op (Q.2.map g.op (φ.2.app (op (a5 f)) s)) := by
        have e : φ.2.app (op (a5 (π.map n0 ≫ f))) (P.2.map b.op s) = Q.2.map ((a8 φ.1).map b).op
          (φ.2.app (op (a5 f)) s) :=
         ac (φ.2.naturality b.op) s
        rw [e, d]; exact cO Q.2 _ _ _
       refine bu a ?_
       exact (bw hnat).trans (dv Q.2 a (Q.2.map g.op (φ.2.app (op (a5 f)) s))) }
 map_id P := aj (funext fun x => by
  rcases x with ⟨⟨c | i⟩⟩
  · rfl
  · refine cN.{u} (fun p => ?_); rcases p with ⟨f, s⟩; have a : f ≫ 𝟙 P.1 = f := av f
    have e := dn P (a5 f) s
    have heq' : eqToHom (bq (fun h => h.toFunctor.obj (a5 f))
     (zI (cg π) P.1)) = eqToHom (bq a5 a) :=
     rfl
    refine bu a ?_
    exact (bw (e.trans (bq (fun u => P.2.map u.op s) heq'))).trans (dv P.2 a s))
 map_comp {P Q R} φ ψ := aj (funext fun x => by
  rcases x with ⟨⟨c | i⟩⟩
  · rfl
  · refine cN.{u} (fun p => ?_); rcases p with ⟨f, s⟩
    have a : f ≫ φ.1 ≫ ψ.1 = (f ≫ φ.1) ≫ ψ.1 := (aw f φ.1 ψ.1).symm; have e := dp φ ψ (a5 f) s
    let t := ψ.2.app (op (a5 (f ≫ φ.1)))
     (φ.2.app (op (a5 f)) s)
    have heq' : eqToHom (bq (fun h => h.toFunctor.obj (a5 f)) (zC (cg π) φ.1 ψ.1)) =
     eqToHom (bq a5 a) := rfl
    refine bu a ?_
    exact (bw (e.trans (bq (fun u => R.2.map u.op t) heq'))).trans (dv R.2 a t))
private def dz {C : Type u} [ar C] {I : Type u} [ar I]
 (π : I ⥤ (Cᵒᵖ ⥤ Type u)) (R : (cf C π)ᵒᵖ ⥤ Type u) (i : I)
 (r : R.obj (op ⟨Sum.inr i⟩)) : π.obj i ⟶ (ce C π).obj R where
 app c := am fun s =>
  R.map (aM (Collage.Hom.het s : (⟨Sum.inl c.unop⟩ : cf C π) ⟶ ⟨Sum.inr i⟩)) r
 naturality {_ _} m := cN.{u} (fun s =>
  c8 R (aM (Collage.Hom.het s : (⟨Sum.inl _⟩ : cf C π) ⟶ ⟨Sum.inr i⟩))
   (aM (Collage.Hom.inl m.unop : (⟨Sum.inl _⟩ : cf C π) ⟶ ⟨Sum.inl _⟩)) r)
private def dA {C : Type u} [ar C] {I : Type u} [ar I]
 (π : I ⥤ (Cᵒᵖ ⥤ Type u)) (R : (cf C π)ᵒᵖ ⥤ Type u) :
 (a4 π ((ce C π).obj R))ᵒᵖ ⥤ Type u where
 obj a := { r : R.obj (op ⟨Sum.inr a.unop.1⟩) // dz π R a.unop.1 r = a.unop.hom }
 map {a₁ a₂} m := am fun y =>
  let d : (⟨Sum.inr a₂.unop.1⟩ : cf C π) ⟶ ⟨Sum.inr a₁.unop.1⟩ := Collage.Hom.inr m.unop.1
  ⟨R.map d.op y.1, aj (funext fun c => cN.{u} (fun s => by
   have b := (c8 R d.op (aM
    (Collage.Hom.het s : (⟨Sum.inl c.unop⟩ : cf C π) ⟶ ⟨Sum.inr a₂.unop.1⟩)) y.1).symm
   change R.map (aM (Collage.Hom.het s :
    (⟨Sum.inl c.unop⟩ : cf C π) ⟶ ⟨Sum.inr a₂.unop.1⟩)) (R.map d.op y.1) =
    a₂.unop.hom.app c s
   exact b.trans ((ac (ak y.2 c) ((π.map m.unop.1).app c s)).trans (ac (ak (aa m.unop) c) s))))⟩
 map_id a := cN.{u} (fun y => bt (ac (R.map_id (op ⟨Sum.inr a.unop.1⟩)) y.1))
 map_comp {_ _ _} m₁ m₂ := cN.{u} (fun y => bt (by
  exact ac (R.map_comp (aM (Collage.Hom.inr m₁.unop.1 : (⟨Sum.inr _⟩ : cf C π) ⟶ ⟨Sum.inr _⟩))
   (aM (Collage.Hom.inr m₂.unop.1 : (⟨Sum.inr _⟩ : cf C π) ⟶ ⟨Sum.inr _⟩)))
   y.1))
private def dB {C : Type u} [ar C] {I : Type u} [ar I]
 (π : I ⥤ (Cᵒᵖ ⥤ Type u)) {e d : (cf C π)ᵒᵖ ⥤ Type u} (b : e ⟶ d) :
 (⟨(ce C π).obj e, dA π e⟩ : cc (cg π)) ⟶
 ⟨(ce C π).obj d, dA π d⟩ where
 base := (ce C π).map b
 fiber :=
  { app := fun a => am fun y =>
     ⟨b.app (op ⟨Sum.inr a.unop.1⟩) y.1, aj (funext fun c => cN.{u} (fun s =>
       (ac (b.naturality (aM (Collage.Hom.het s : (⟨Sum.inl c.unop⟩ : cf C π) ⟶
         ⟨Sum.inr a.unop.1⟩))) y.1).symm.trans
        (bq (b.app (op ⟨Sum.inl c.unop⟩)) (ac (ak y.2 c) s))))⟩
    naturality := fun {_ _} m => cN.{u} (fun y => bt (by
     exact ac (b.naturality (aM (Collage.Hom.inr m.unop.1 :
       (⟨Sum.inr _⟩ : cf C π) ⟶ ⟨Sum.inr _⟩))) y.1)) }
private def dC {C : Type u} [ar C] {I : Type u} [ar I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) :
 ((cf C π)ᵒᵖ ⥤ Type u) ⥤ cc (cg π) where
 obj R := ⟨(ce C π).obj R, dA π R⟩
 map α := dB π α
 map_id R := dl rfl fun a y => bt (by
  have d := bq Subtype.val (dn ⟨(ce C π).obj R, dA π R⟩ a y)
  refine (bq Subtype.val (cQ (dA π R) _ _)).trans (Eq.trans ?_ d.symm)
  let u := eqToHom (bq (fun b => b.toFunctor.obj a)
   (zI (cg π) ((ce C π).obj R)))
  have c : u.1 = 𝟙 a.1 := (du _).trans (bm _ _)
  refine Eq.trans ?_ (show R.map (aM (Collage.Hom.inr u.1 :
    (⟨Sum.inr a.1⟩ : cf C π) ⟶ ⟨Sum.inr a.1⟩)) y.1 = y.1 by
    rw [c]; exact cQ R ⟨Sum.inr a.1⟩ y.1).symm
  rfl)
 map_comp {_ _ R3} α β := dl rfl fun a y => bt (by
  have d := bq Subtype.val (dp (dB π α) (dB π β) a y)
  refine (bq Subtype.val (cQ (dA π R3) _ _)).trans (Eq.trans ?_ d.symm)
  let u := eqToHom (bq (fun b => b.toFunctor.obj a)
   (zC (cg π) ((ce C π).map α) ((ce C π).map β)))
  have c : u.1 = 𝟙 a.1 := (du _).trans (bm _ _)
  let t : R3.obj (op ⟨Sum.inr a.1⟩) := β.app (op ⟨Sum.inr a.1⟩) (α.app (op ⟨Sum.inr a.1⟩) y.1)
  exact (show R3.map (aM (Collage.Hom.inr u.1 : (⟨Sum.inr a.1⟩ : cf C π) ⟶ ⟨Sum.inr a.1⟩)) t = t by
   rw [c]; exact cQ R3 ⟨Sum.inr a.1⟩ t).symm)
private lemma dD {C : Type u} [ar C] {I : Type u} [ar I]
 {π : I ⥤ (Cᵒᵖ ⥤ Type u)} {X : Cᵒᵖ ⥤ Type u} (a : a4 π X) :
 a5 a.hom = a := by
 rcases a with ⟨_, ⟨⟨⟩⟩, _⟩; rfl

/-- Collage equivalence. -/
theorem collage_presheaf_fibredEquivalence (C : Type u) [SmallCategory C]
    {I : Type u} [SmallCategory I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) :
    ∃ Φ : PresheafGrothendieck (displayedFamilial π) ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
      IsFibredEquivalence (PresheafGrothendieck.proj (displayedFamilial π))
        (collageRestrict C π) Φ := by
 let F := dy π
 have n : F.FullyFaithful :=
  { preimage := fun {P Q} α =>
     { base := (ce C π).map α
       fiber :=
        { app := fun a => am fun s =>
           let E := dD a.unop
           let p := α.app (op ⟨Sum.inr a.unop.1⟩)
            ⟨a.unop.hom, P.2.map (eqToHom E).op s⟩
           have q : p.1 = a.unop.hom ≫ (ce C π).map α := aj (funext fun c => cN.{u} (fun z =>
             (ac (α.naturality (aM (Collage.Hom.het z :
               (⟨Sum.inl c.unop⟩ : cf C π) ⟶ ⟨Sum.inr a.unop.1⟩)))
              ⟨a.unop.hom, P.2.map (eqToHom E).op s⟩).symm))
           Q.2.map (eqToHom ((dD ((a8 ((ce C π).map α)).obj a.unop)).symm.trans
            (bq a5 q.symm))).op p.2
          naturality := fun {a₁ a₂} m => cN.{u} (fun s => by
           have d := ac (α.naturality (aM (Collage.Hom.inr m.unop.1 :
             (⟨Sum.inr a₂.unop.1⟩ : cf C π) ⟶ ⟨Sum.inr a₁.unop.1⟩)))
            ⟨a₁.unop.hom, P.2.map (eqToHom (dD a₁.unop)).op s⟩
           have o : (F.obj P).map (aM (Collage.Hom.inr m.unop.1 :
            (⟨Sum.inr a₂.unop.1⟩ : cf C π) ⟶ ⟨Sum.inr a₁.unop.1⟩))
            ⟨a₁.unop.hom, P.2.map (eqToHom (dD a₁.unop)).op s⟩ =
            ⟨a₂.unop.hom, P.2.map (eqToHom (dD a₂.unop)).op (P.2.map m.unop.op s)⟩ := by
            have hw := aa m.unop; refine bu hw ?_
            let w : a5 (π.map m.unop.1 ≫ a₁.unop.hom) ⟶
             a5 a₁.unop.hom := a6 m.unop.1 rfl
            have J : w ≫ eqToHom (dD a₁.unop) = eqToHom (bq a5 hw) ≫
              eqToHom (dD a₂.unop) ≫ m.unop :=
             a9 _ _ (by
              have H : (w ≫ eqToHom (dD a₁.unop)).1 = m.unop.1 := (bq (m.unop.1 ≫ ·) ((du _).trans
                (bm _ _))).trans (av _)
              have h : (eqToHom (bq a5 hw) ≫ eqToHom (dD a₂.unop) ≫ m.unop).1 = m.unop.1 :=
               (bq (· ≫ (eqToHom (dD a₂.unop) ≫ m.unop).1) ((du (bq a5 hw)).trans (bm _ _))).trans
                ((au _).trans ((bq (· ≫ m.unop.1) ((du _).trans (bm _ _))).trans (au _)))
              exact H.trans h.symm)
            have K : P.2.map w.op (P.2.map (eqToHom (dD a₁.unop)).op s) =
             P.2.map (eqToHom (bq a5 hw)).op
              (P.2.map (eqToHom (dD a₂.unop)).op (P.2.map m.unop.op s)) :=
             (cO P.2 _ _ s).symm.trans ((bq (fun k => P.2.map k.op s) J).trans
               ((cO P.2 _ _ s).trans (bq _ (cO P.2 _ _ s))))
            exact (bw K).trans (dv P.2 hw _)
           change α.app _ ((F.obj P).map (aM (Collage.Hom.inr m.unop.1 :
            (⟨Sum.inr a₂.unop.1⟩ : cf C π) ⟶ ⟨Sum.inr a₁.unop.1⟩)) _) =
            (F.obj Q).map (aM (Collage.Hom.inr m.unop.1 :
             (⟨Sum.inr a₂.unop.1⟩ : cf C π) ⟶ ⟨Sum.inr a₁.unop.1⟩)) _ at d
           rw [o] at d
           let p₁ := α.app (op ⟨Sum.inr a₁.unop.1⟩)
            ⟨a₁.unop.hom, P.2.map (eqToHom (dD a₁.unop)).op s⟩
           let p₂ := α.app (op ⟨Sum.inr a₂.unop.1⟩)
            ⟨a₂.unop.hom, P.2.map (eqToHom (dD a₂.unop)).op (P.2.map m.unop.op s)⟩
           have l : p₂.1 = π.map m.unop.1 ≫ p₁.1 := bq Sigma.fst d
           let e : a5 (π.map m.unop.1 ≫ p₁.1) ⟶
            a5 p₁.1 := a6 m.unop.1 rfl
           have A : p₂.2 = Q.2.map (eqToHom (bq a5 l)).op
            (Q.2.map e.op p₁.2) := bx ((Sigma.ext_iff.1 d).2.trans
            (dv Q.2 l (Q.2.map e.op p₁.2)).symm)
           change Q.2.map (eqToHom _).op p₂.2 = Q.2.map ((a8 ((ce C π).map α)).map m.unop).op
             (Q.2.map (eqToHom _).op p₁.2)
           rw [A]; refine (cR Q.2 _ _ (Q.2.map e.op p₁.2)).trans ?_
           have B : ∀ (b : (a8 ((ce C π).map α)).obj a₂.unop = a5 (π.map m.unop.1 ≫ p₁.1))
            (D : (a8 ((ce C π).map α)).obj a₁.unop =
            a5 p₁.1),
            eqToHom b ≫ e =
            (a8 ((ce C π).map α)).map m.unop ≫
             eqToHom D := fun b D => a9 _ _
            (((bq (· ≫ m.unop.1) ((du b).trans (bm _ _))).trans (au m.unop.1)).trans
             ((bq (m.unop.1 ≫ ·) ((du D).trans (bm _ _))).trans (av m.unop.1)).symm)
           exact (cO Q.2 _ e p₁.2).symm.trans ((bq (fun k => Q.2.map k.op p₁.2) (B _ _)).trans
             (cO Q.2 _ _ p₁.2))) } }
    map_preimage := fun {P Q} α => aj (funext fun x => by
     rcases x with ⟨⟨c | i⟩⟩
     · rfl
     · exact cN.{u} (fun ⟨f, s⟩ => by
        let p := α.app (op ⟨Sum.inr i⟩)
         ⟨f, P.2.map (eqToHom (dD (a5 f))).op s⟩
        have G : P.2.map (eqToHom (dD (a5 f))).op s = s := cQ P.2 _ s
        have q : f ≫ (ce C π).map α = p.1 := aj (funext fun c => cN.{u} (fun z => by
          have := ac (α.naturality (aM (Collage.Hom.het z :
            (⟨Sum.inl c.unop⟩ : cf C π) ⟶ ⟨Sum.inr i⟩)))
           ⟨f, P.2.map (eqToHom (dD (a5 f))).op s⟩
          exact this))
        change (⟨f ≫ (ce C π).map α, Q.2.map (eqToHom _).op p.2⟩ :
         (g : π.obj i ⟶ Q.1) × Q.2.obj (op (a5 g))) =
         α.app (op ⟨Sum.inr i⟩) ⟨f, s⟩
        have j : p = α.app (op ⟨Sum.inr i⟩) ⟨f, s⟩ := bq (α.app (op ⟨Sum.inr i⟩)) (bu rfl (bw G))
        refine (bu q ?_).trans j
        exact dv Q.2 q p.2))
    preimage_map := fun {P Q} φ => dl rfl fun a s => by
     refine (cQ Q.2 _ _).trans ?_; have d := ac (φ.2.naturality (eqToHom (dD a)).op) s
     change φ.2.app _ (P.2.map (eqToHom (dD a)).op s) = Q.2.map ((a8 φ.1).map (eqToHom (dD a))).op
       (φ.2.app (op a) s) at d
     exact (bq (Q.2.map (eqToHom _).op) d).trans
      ((bq (fun k => Q.2.map (eqToHom _).op (Q.2.map k.op (φ.2.app (op a) s)))
       (bn (a8 φ.1) (dD a))).trans
       ((cR Q.2 _ _ (φ.2.app (op a) s)).trans (cQ Q.2 _ (φ.2.app (op a) s)))) }
 have _ : F.Full := n.full; have _ : F.Faithful := n.faithful
 have _ : F.EssSurj :=
  { mem_essImage := fun R => ⟨(dC π).obj R, ⟨al (fun x =>
      match x with
      | ⟨⟨Sum.inl c⟩⟩ => bF (R.obj (op ⟨Sum.inl c⟩))
      | ⟨⟨Sum.inr i⟩⟩ => aJ
       { toFun := fun p => p.2.1, invFun := fun r => ⟨dz π R i r, ⟨r, rfl⟩⟩
         left_inv := fun p => by
          rcases p with ⟨f, ⟨r, h⟩⟩; have hr' : dz π R i r = f := h
          exact bu hr' ((Subtype.heq_iff_coe_eq (fun t =>
           iff_of_eq (bq (dz π R i t = ·) hr'))).2 rfl)
         right_inv := fun _ => rfl })
     (fun {x y} m => by
      rcases x with ⟨⟨_ | _⟩⟩ <;> rcases y with ⟨⟨_ | _⟩⟩ <;>
       rcases m with ⟨m⟩ <;> cases m
      · exact (av _).trans (au _).symm
      · exact cN.{u} (fun ⟨_, ⟨_, h⟩⟩ =>
         (ac (ak h _) _).symm)
      · rfl)⟩⟩ }
 have _ : F.IsEquivalence := {}; exact ⟨F.asEquivalence, ⟨bF _⟩⟩

private def dE {A E : Type u} [ar A] [ar E] (F : A ⥤ E) (P : Aᵒᵖ ⥤ Type u) (e : E) : Type u :=
 (a : A) × (e ⟶ F.obj a) × P.obj (op a)
private def dF {A E : Type u} [ar A] [ar E]
 (F : A ⥤ E) (P : Aᵒᵖ ⥤ Type u) (e : E) : dE F P e → dE F P e → Prop :=
 fun u v => ∃ β : v.1 ⟶ u.1, u.2.1 = v.2.1 ≫ F.map β ∧ v.2.2 = P.map β.op u.2.2
private def dG {A E : Type u} [ar A] [ar E] (F : A ⥤ E) (P : Aᵒᵖ ⥤ Type u) : Eᵒᵖ ⥤ Type u where
 obj e := Quot (dF F P e.unop)
 map γ := am (Quot.lift (fun u => Quot.mk _ ⟨u.1, γ.unop ≫ u.2.1, u.2.2⟩)
  (fun _ _ ⟨a, c, b⟩ => bz ⟨a, by dsimp; rw [c, aw], b⟩))
 map_id _ := by
  ext q; refine Quot.inductionOn q fun u => ?_
  exact bq (Quot.mk _) (bu rfl (bw (bv (au _) rfl)))
 map_comp _ _ := by
  ext q; refine Quot.inductionOn q fun u => ?_
  exact bq (Quot.mk _) (bu rfl (bw (bv (aw _ _ _) rfl)))
private def dH {A E : Type u} [ar A] [ar E] (F : A ⥤ E) (P : Aᵒᵖ ⥤ Type u) : P ⟶ F.op ⋙ dG F P where
 app a := am fun x => Quot.mk _ ⟨a.unop, 𝟙 (F.obj a.unop), x⟩
 naturality {a₁ a₂} β := by ext x; exact (bz ⟨β.unop, by simp, rfl⟩).symm
private def dI {A E : Type u} [ar A] [ar E]
 (F : A ⥤ E) {P : Aᵒᵖ ⥤ Type u} {Q : Eᵒᵖ ⥤ Type u} (a : P ⟶ F.op ⋙ Q) :
 dG F P ⟶ Q where
 app _ := am (Quot.lift (fun u => Q.map u.2.1.op (a.app (op u.1) u.2.2)) (fun u v ⟨b, d, c⟩ => by
   dsimp; rw [d, c, op_comp, c8]; have hnat := ac (a.naturality b.op) u.2.2; dsimp at hnat
   rw [hnat]))
 naturality {e1 e2} γ := cN.{u} (fun q =>
  Quot.inductionOn q fun u =>
   c8 Q u.2.1.op γ (a.app (op u.1) u.2.2))
private lemma dJ {A E : Type u} [ar A] [ar E]
 (F : A ⥤ E) {P : Aᵒᵖ ⥤ Type u} {Q : Eᵒᵖ ⥤ Type u} (b : P ⟶ F.op ⋙ Q) :
 dH F P ≫ ah F.op (dI F b) = b := by
 ext a x; exact ac (Q.map_id (op (F.obj a.unop))) (b.app a x)
private lemma dK {A E : Type u} [ar A] [ar E]
 (F : A ⥤ E) {P : Aᵒᵖ ⥤ Type u} {Q : Eᵒᵖ ⥤ Type u} (c b : dG F P ⟶ Q)
 (h : dH F P ≫ ah F.op c = dH F P ≫ ah F.op b) : c = b := by
 ext e q; refine Quot.inductionOn q fun ⟨a, d, x⟩ => ?_
 have i := ac (c.naturality d.op) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩)
 change c.app e (Quot.mk _ ⟨a, d ≫ 𝟙 (F.obj a), x⟩) =
  Q.map d.op (c.app (op (F.obj a)) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩)) at i
 have g := ac (b.naturality d.op) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩)
 change b.app e (Quot.mk _ ⟨a, d ≫ 𝟙 (F.obj a), x⟩) =
  Q.map d.op (b.app (op (F.obj a)) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩)) at g
 have j : c.app (op (F.obj a)) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩) =
  b.app (op (F.obj a)) (Quot.mk _ ⟨a, 𝟙 (F.obj a), x⟩) :=
  ac (ak h (op a)) x
 rw [av] at i g; exact i.trans ((bq (Q.map d.op) j).trans g.symm)
private lemma pmap_eq_of_eq₂ {K : Type u} [ar K] (P : Kᵒᵖ ⥤ Type u)
 {a b c : K} (e : a = b) (d : b = c) {x : P.obj (op c)} {y : P.obj (op a)}
 (h : P.map (eqToHom e).op (P.map (eqToHom d).op x) = y) :
 x = P.map (eqToHom (e.trans d).symm).op y := by
 rw [← h, cR, cR]; exact (cQ P c x).symm
private noncomputable def dM {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u})
 {J : Type u} [ar J] (M : J ⥤ cc D) :
 J ⥤ ((D.obj (colimit (M ⋙ ca D)))ᵒᵖ ⥤ Type u) :=
 let Y : B := colimit (M ⋙ ca D)
 let a : ∀ j : J, (M.obj j).1 ⟶ Y := fun j => colimit.ι (M ⋙ ca D) j
 { obj := fun j => dG (tF (D.map (a j))) (M.obj j).2
   map := fun {j₁ j2} w => dI (tF (D.map (a j₁))) ((M.map w).2 ≫ ah (tF (D.map (M.map w).1)).op
      (dH (tF (D.map (a j2))) (M.obj j2).2) ≫
     eqToHom (bq (fun e : D.obj (M.obj j₁).1 ⟶ D.obj Y =>
       e.toFunctor.op ⋙ dG (tF (D.map (a j2))) (M.obj j2).2)
      ((D.map_comp (M.map w).1 (a j2)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w)))))
   map_id := fun j => dK (tF (D.map (a j))) _ _ (by
    rw [dJ]; refine aj (funext fun d => cN.{u} (fun x => ?_))
    have r := di ((D.map_comp (M.map (𝟙 j)).1 (a j)).symm.trans
      (bq D.map (colimit.w (M ⋙ ca D) (𝟙 j))))
     (dG (tF (D.map (a j))) (M.obj j).2) d.unop
     ((dH (tF (D.map (a j))) (M.obj j).2).app
      (op ((D.map (M.map (𝟙 j)).1).toFunctor.obj d.unop)) ((M.map (𝟙 j)).2.app d x))
    refine r.trans ?_; have o := zI M j
    have A := dm o d.unop x; rw [dn] at A
    have c : (D.map (M.map (𝟙 j)).1).toFunctor.obj d.unop = d.unop :=
     (bq (fun b => tO (D.map b) d.unop) (bq cb o)).trans
      (bq (fun e => e.toFunctor.obj d.unop) (D.map_id (M.obj j).1))
    have hnat := ac ((dH (tF (D.map (a j))) (M.obj j).2).naturality (eqToHom c.symm).op)
     ((M.map (𝟙 j)).2.app d x)
    have m := ac ((dH (tF (D.map (a j))) (M.obj j).2).naturality
      (eqToHom (bq (fun e => e.toFunctor.obj d.unop) (D.map_id (M.obj j).1))).op) x
    dsimp at hnat m
    have z : (dG (tF (D.map (a j))) (M.obj j).2).map (eqToHom (bq (fun e => e.toFunctor.obj d.unop)
      ((D.map_comp (M.map (𝟙 j)).1 (a j)).symm.trans (bq D.map (colimit.w (M ⋙ ca D)
        (𝟙 j)))).symm)).op
     ((dH (tF (D.map (a j))) (M.obj j).2).app _ ((M.map (𝟙 j)).2.app d x)) =
     (dG (tF (D.map (a j))) (M.obj j).2).map (tM (D.map (a j)) (eqToHom c.symm)).op
      ((dH (tF (D.map (a j))) (M.obj j).2).app _ ((M.map (𝟙 j)).2.app d x)) :=
     bq (fun u => (dG (tF (D.map (a j))) (M.obj j).2).map u.op _)
      (bn (tF (D.map (a j))) c.symm).symm
    rw [z, ← hnat]
    have i : (M.obj j).2.map (eqToHom c.symm).op ((M.map (𝟙 j)).2.app d x) = x :=
     (cR (M.obj j).2 (bq (fun e => e.toFunctor.obj d.unop)
      (D.map_id (M.obj j).1)).symm (bq (fun b => tO (D.map b) d.unop)
      (bq cb o).symm)
      ((M.map (𝟙 j)).2.app d x)).symm.trans
      ((bq _ A).trans ((cR (M.obj j).2 _ _ x).trans (cQ (M.obj j).2 d.unop x)))
    exact bq _ i)
   map_comp := fun {j₁ j2 j3} w1 w2 => dK (tF (D.map (a j₁))) _ _ (by
    let l := (M.map w1).2 ≫ ah (tF (D.map (M.map w1).1)).op
      (dH (tF (D.map (a j2))) (M.obj j2).2) ≫
     eqToHom (bq (fun e => e.toFunctor.op ⋙ dG (tF (D.map (a j2))) (M.obj j2).2)
      ((D.map_comp (M.map w1).1 (a j2)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w1))))
    let h := (M.map w2).2 ≫ ah (tF (D.map (M.map w2).1)).op
      (dH (tF (D.map (a j3))) (M.obj j3).2) ≫
     eqToHom (bq (fun e => e.toFunctor.op ⋙ dG (tF (D.map (a j3))) (M.obj j3).2)
      ((D.map_comp (M.map w2).1 (a j3)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w2))))
    have t : ah (tF (D.map (a j₁))).op (dI (tF (D.map (a j₁))) l ≫ dI (tF (D.map (a j2))) h) =
     ah (tF (D.map (a j₁))).op (dI (tF (D.map (a j₁))) l) ≫ ah (tF (D.map (a j₁))).op
       (dI (tF (D.map (a j2))) h) := rfl
    refine (dJ (tF (D.map (a j₁))) _).trans (Eq.trans ?_ ((bq (dH _ _ ≫ ·) t).trans
      ((aw _ _ _).symm.trans (bq (· ≫ _) (dJ (tF (D.map (a j₁))) l)))).symm)
    refine aj (funext fun d => cN.{u} (fun x => ?_))
    have F := di ((D.map_comp (M.map (w1 ≫ w2)).1 (a j3)).symm.trans
      (bq D.map (colimit.w (M ⋙ ca D) (w1 ≫ w2))))
     (dG (tF (D.map (a j3))) (M.obj j3).2) d.unop
     ((dH (tF (D.map (a j3))) (M.obj j3).2).app
      (op ((D.map (M.map (w1 ≫ w2)).1).toFunctor.obj d.unop))
      ((M.map (w1 ≫ w2)).2.app d x))
    have E := di ((D.map_comp (M.map w1).1 (a j2)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w1)))
     (dG (tF (D.map (a j2))) (M.obj j2).2) d.unop
     ((dH (tF (D.map (a j2))) (M.obj j2).2).app
      (op (tO (D.map (M.map w1).1) d.unop)) ((M.map w1).2.app d x))
    refine F.trans (Eq.symm ((bq ((dI (tF (D.map (a j2))) h).app
     (op (tO (D.map (a j₁)) d.unop))) E).trans ?_))
    let p := ((D.map_comp (M.map w1).1 (a j2)).symm.trans
     (bq D.map (colimit.w (M ⋙ ca D) w1))).symm
    have hnat := ac ((dI (tF (D.map (a j2))) h).naturality
      (eqToHom (bq (fun e => e.toFunctor.obj d.unop) p)).op)
     ((dH (tF (D.map (a j2))) (M.obj j2).2).app
      (op (tO (D.map (M.map w1).1) d.unop)) ((M.map w1).2.app d x))
    have y := ac (ak (dJ (tF (D.map (a j2))) h) (op (tO (D.map (M.map w1).1) d.unop)))
     ((M.map w1).2.app d x)
    have hlu' := y.trans (di ((D.map_comp (M.map w2).1 (a j3)).symm.trans
     (bq D.map (colimit.w (M ⋙ ca D) w2)))
     (dG (tF (D.map (a j3))) (M.obj j3).2)
     (tO (D.map (M.map w1).1) d.unop)
     ((dH (tF (D.map (a j3))) (M.obj j3).2).app _ ((M.map w2).2.app _ ((M.map w1).2.app d x))))
    refine Eq.trans hnat ((bq ((dG (tF (D.map (a j3)))
     (M.obj j3).2).map (eqToHom _).op) hlu').trans ?_)
    have n := zC M w1 w2; have q := dm n d.unop x; rw [dp] at q
    have c : (D.map (M.map (w1 ≫ w2)).1).toFunctor.obj d.unop =
     tO (D.map (M.map w2).1) (tO (D.map (M.map w1).1) d.unop) :=
     (bq (fun b => tO (D.map b) d.unop) (bq cb n)).trans
      (bq (fun e => e.toFunctor.obj d.unop) (D.map_comp (M.map w1).1 (M.map w2).1))
    have g := ac ((dH (tF (D.map (a j3))) (M.obj j3).2).naturality (eqToHom c.symm).op)
     ((M.map (w1 ≫ w2)).2.app d x)
    dsimp at g
    have i : (M.obj j3).2.map (eqToHom c.symm).op ((M.map (w1 ≫ w2)).2.app d x) =
     (M.map w2).2.app (op (tO (D.map (M.map w1).1) d.unop)) ((M.map w1).2.app d x) :=
     (cR (M.obj j3).2 (bq (fun e => e.toFunctor.obj d.unop)
      (D.map_comp (M.map w1).1 (M.map w2).1)).symm
      (bq (fun b => tO (D.map b) d.unop) (bq cb n).symm)
      ((M.map (w1 ≫ w2)).2.app d x)).symm.trans
      ((bq _ q).trans ((cR (M.obj j3).2 _ _ _).trans (cQ (M.obj j3).2 _ _)))
    rw [i] at g; let s := dG (tF (D.map (a j3))) (M.obj j3).2
    have C := g.trans (bq (fun k => s.map k.op ((dH (tF (D.map (a j3))) (M.obj j3).2).app _
      ((M.map (w1 ≫ w2)).2.app d x)))
     (bn (tF (D.map (a j3))) c.symm))
    exact (cR s _ _ _).trans ((bq (s.map (eqToHom _).op) C).trans (cR s _ _ _))) }
private noncomputable def dN {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u})
 {J : Type u} [ar J] (M : J ⥤ cc D) :
 Cocone M :=
 let Y : B := colimit (M ⋙ ca D)
 let c : ∀ j : J, (M.obj j).1 ⟶ Y := fun j => colimit.ι (M ⋙ ca D) j
 let a := dM D M
 { pt := ⟨Y, colimit a⟩
   ι :=
    { app := fun j =>
       { base := c j
         fiber := dH (tF (D.map (c j))) (M.obj j).2 ≫ ah (tF (D.map (c j))).op (colimit.ι a j) }
      naturality := fun {j₁ j2} w => dl ((colimit.w (M ⋙ ca D) w).trans (av (c j₁)).symm)
       fun d x => by
        let pt : cc D := ⟨Y, colimit a⟩
        let h : ∀ j, M.obj j ⟶ pt := fun j =>
         ⟨c j, dH (tF (D.map (c j))) (M.obj j).2 ≫ ah (tF (D.map (c j))).op (colimit.ι a j)⟩
        have g := (D.map_comp (M.map w).1 (c j2)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w))
        let m := (M.map w).2 ≫ ah (tF (D.map (M.map w).1)).op
          (dH (tF (D.map (c j2))) (M.obj j2).2) ≫
         eqToHom (bq (fun i => i.toFunctor.op ⋙ dG (tF (D.map (c j2))) (M.obj j2).2) g)
        have hw := ac (ak (colimit.w a w) (op (tO (D.map (c j₁)) d)))
         ((dH (tF (D.map (c j₁))) (M.obj j₁).2).app (op d) x)
        have l := (ac (ak (dJ (tF (D.map (c j₁))) m) (op d)) x).trans
         (di g (dG (tF (D.map (c j2))) (M.obj j2).2) d ((dH (tF (D.map (c j2))) (M.obj j2).2).app
           (op (tO (D.map (M.map w).1) d)) ((M.map w).2.app (op d) x)))
        have hnat := ac (zN (colimit.ι a j2) (eqToHom (bq (fun i => i.toFunctor.obj d) g.symm)).op)
         ((dH (tF (D.map (c j2))) (M.obj j2).2).app
          (op (tO (D.map (M.map w).1) d)) ((M.map w).2.app (op d) x))
        have e := bq (fun b => tO (D.map b) d) (av (c j₁))
        have k := ((bq ((colimit.ι a j2).app _) l).trans hnat).symm.trans hw
        have n := (cR (colimit a) e _ _).symm.trans ((bq ((colimit a).map (eqToHom e).op) k).trans
          (dm (av (h j₁)).symm d x))
        exact (bq ((colimit a).map (eqToHom _).op) (dp (M.map w) (h j2) d x)).trans
         ((cR (colimit a) _ _ _).trans n) } }
private noncomputable def dO {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u})
 {J : Type u} [ar J] (M : J ⥤ cc D) :
 IsColimit (dN D M) := by
 let c := dN D M; let a : ∀ j : J, (M.obj j).1 ⟶ c.pt.1 := fun j => colimit.ι (M ⋙ ca D) j
 let h := dM D M
 let i : ∀ s : Cocone M,
  Cocone h := fun s =>
  let g : c.pt.1 ⟶ s.pt.1 := colimit.desc (M ⋙ ca D) ((ca D).mapCocone s)
  { pt := (tF (D.map g)).op ⋙ s.pt.2
    ι :=
     { app := fun j => dI (tF (D.map (a j)))
        ((s.ι.app j).2 ≫ eqToHom (bq (fun l => l.toFunctor.op ⋙ s.pt.2) ((bq D.map (colimit.ι_desc
          ((ca D).mapCocone s) j).symm).trans
          (D.map_comp (a j) g))))
       naturality := fun {j₁ j2} w => dK (tF (D.map (a j₁))) _ _ (by
        let k : (M.obj j2).2 ⟶ (tF (D.map (a j2))).op ⋙ (tF (D.map g)).op ⋙ s.pt.2 :=
         (s.ι.app j2).2 ≫ eqToHom (bq (fun l => l.toFunctor.op ⋙ s.pt.2) ((bq D.map (colimit.ι_desc
           ((ca D).mapCocone s) j2).symm).trans
           (D.map_comp (a j2) g)))
        have y : ah (tF (D.map (a j₁))).op (h.map w ≫ dI (tF (D.map (a j2))) k) =
         ah (tF (D.map (a j₁))).op (h.map w) ≫ ah (tF (D.map (a j₁))).op
           (dI (tF (D.map (a j2))) k) := rfl
        refine ((bq (dH _ _ ≫ ·) y).trans ((aw _ _ _).symm.trans
          (bq (· ≫ _) (dJ (tF (D.map (a j₁))) _)))).trans
         (Eq.trans ?_ (dJ (tF (D.map (a j₁))) _).symm)
        refine aj (funext fun d => cN.{u} (fun x => ?_))
        have H := di ((D.map_comp (M.map w).1 (a j2)).symm.trans
          (bq D.map (colimit.w (M ⋙ ca D) w)))
         (dG (tF (D.map (a j2))) (M.obj j2).2) d.unop
         ((dH (tF (D.map (a j2))) (M.obj j2).2).app
          (op (tO (D.map (M.map w).1) d.unop)) ((M.map w).2.app d x))
        have G := di ((bq D.map (colimit.ι_desc ((ca D).mapCocone s) j₁).symm).trans
          (D.map_comp (a j₁) g)) s.pt.2 d.unop ((s.ι.app j₁).2.app d x)
        refine (bq ((dI (tF (D.map (a j2))) k).app
         (op (tO (D.map (a j₁)) d.unop))) H).trans (Eq.trans ?_ G.symm)
        let o := ((D.map_comp (M.map w).1 (a j2)).symm.trans
         (bq D.map (colimit.w (M ⋙ ca D) w))).symm
        have hnat := ac ((dI (tF (D.map (a j2))) k).naturality
          (eqToHom (bq (fun l => l.toFunctor.obj d.unop) o)).op)
         ((dH (tF (D.map (a j2))) (M.obj j2).2).app _ ((M.map w).2.app d x))
        have A := ac (ak (dJ (tF (D.map (a j2))) k) (op (tO (D.map (M.map w).1) d.unop)))
         ((M.map w).2.app d x)
        have hnat' : (dI (tF (D.map (a j2))) k).app (op (tO (D.map (a j₁)) d.unop))
         ((dG (tF (D.map (a j2))) (M.obj j2).2).map
          (eqToHom (bq (fun l => l.toFunctor.obj d.unop) o)).op
          ((dH (tF (D.map (a j2))) (M.obj j2).2).app _ ((M.map w).2.app d x))) =
         s.pt.2.map ((tF (D.map g)).map (eqToHom (bq (fun l => l.toFunctor.obj d.unop) o))).op
          ((dI (tF (D.map (a j2))) k).app _ ((dH (tF (D.map (a j2))) (M.obj j2).2).app _
            ((M.map w).2.app d x))) := hnat
        refine hnat'.trans ((bq (s.pt.2.map ((tF (D.map g)).map _).op)
         (A.trans (di ((bq D.map (colimit.ι_desc ((ca D).mapCocone s) j2).symm).trans
          (D.map_comp (a j2) g)) s.pt.2 _ _))).trans ?_)
        have z := (bq (s.pt.2.map (eqToHom _).op) (dp (M.map w) (s.ι.app j2) d.unop x)).symm.trans
         (dm (s.w w) d.unop x)
        rw [bn]
        exact (cR s.pt.2 _ _ _).trans ((cR s.pt.2 _ _ _).symm.trans (bq (s.pt.2.map (eqToHom _).op)
           ((cR s.pt.2 _ _ _).symm.trans z)))) } }
 exact
  { desc := fun s =>
     { base := colimit.desc (M ⋙ ca D) ((ca D).mapCocone s), fiber := colimit.desc h (i s) }
    fac := fun s j => dl (colimit.ι_desc ((ca D).mapCocone s) j) fun d x => by
      rw [dp]
      have F := ac (ak (colimit.ι_desc (i s) j) (op (tO (D.map (a j)) d)))
       ((dH (tF (D.map (a j))) (M.obj j).2).app (op d) x)
      let g := colimit.desc (M ⋙ ca D)
       ((ca D).mapCocone s)
      let p : (M.obj j).2 ⟶ (tF (D.map (a j))).op ⋙ (tF (D.map g)).op ⋙ s.pt.2 :=
       (s.ι.app j).2 ≫ eqToHom (bq (fun l => l.toFunctor.op ⋙ s.pt.2) ((bq D.map (colimit.ι_desc
         ((ca D).mapCocone s) j).symm).trans
         (D.map_comp (a j) g)))
      have hlu' := ac (ak (dJ (tF (D.map (a j))) p) (op d)) x
      have r := F.trans (hlu'.trans (di ((bq D.map (colimit.ι_desc
        ((ca D).mapCocone s) j).symm).trans (D.map_comp (a j) g))
       s.pt.2 d ((s.ι.app j).2.app (op d) x)))
      exact ((cR s.pt.2 _ _ _).trans ((bq (s.pt.2.map (eqToHom _).op) r).trans
        (cR s.pt.2 _ _ _))).trans (cQ s.pt.2 _ _)
    uniq := fun s m E => by
     have n : m.1 = colimit.desc (M ⋙ ca D) ((ca D).mapCocone s) := colimit.hom_ext fun j =>
       (bq cb (E j)).trans (colimit.ι_desc ((ca D).mapCocone s) j).symm
     refine dl n fun e q => ?_
     suffices t : m.2 ≫ eqToHom (bq (fun b => (tF (D.map b)).op ⋙ s.pt.2) n) =
      colimit.desc h (i s) by
      have K := ac (ak t (op e)) q; exact (dk n s.pt.2 e (m.2.app (op e) q)).symm.trans K
     let g := colimit.desc (M ⋙ ca D)
      ((ca D).mapCocone s)
     refine (colimit.isColimit h).hom_ext fun j => ?_
     let p : (M.obj j).2 ⟶ (tF (D.map (a j))).op ⋙ (tF (D.map g)).op ⋙ s.pt.2 :=
      (s.ι.app j).2 ≫ eqToHom (bq (fun l => l.toFunctor.op ⋙ s.pt.2) ((bq D.map (colimit.ι_desc
        ((ca D).mapCocone s) j).symm).trans
        (D.map_comp (a j) g)))
     refine (dK (tF (D.map (a j))) (colimit.ι h j ≫
       (m.2 ≫ eqToHom (bq (fun b => (tF (D.map b)).op ⋙ s.pt.2) n)))
      (dI (tF (D.map (a j))) p) ?_).trans
      (colimit.ι_desc (i s) j).symm
     refine Eq.trans ?_ (dJ (tF (D.map (a j))) p).symm
     refine aj (funext fun d => cN.{u} (fun x => ?_))
     have C := pmap_eq_of_eq₂ s.pt.2 _ _ ((bq (s.pt.2.map (eqToHom _).op)
      (dp (c.ι.app j) m d.unop x)).symm.trans (dm (E j) d.unop x))
     refine (dk n s.pt.2 (tO (D.map (a j)) d.unop) _).trans
      (Eq.trans ?_ (di ((bq D.map (colimit.ι_desc ((ca D).mapCocone s) j).symm).trans
       (D.map_comp (a j) g)) s.pt.2 d.unop _).symm)
     exact (bq (s.pt.2.map (eqToHom _).op) C).trans (cR s.pt.2 _ _ _) }
private def dP {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : B ⥤ cc D where
 obj X := ci D X
 map f :=
  { base := f
    fiber :=
     { app := fun _ => am fun e => bA e
       naturality := fun {_ _} _ => cN.{u} (fun e => bA e) } }
 map_id _ := dl rfl fun _ e => bA e; map_comp _ _ := dl rfl fun _ e => bA e
private def dQ {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : B ⥤ cc D where
 obj X := unitFiberObj D X
 map f :=
  { base := f
    fiber :=
     { app := fun _ => am fun _ => ⟨⟩
       naturality := fun {_ _} _ => rfl } }
 map_id _ := dl rfl fun _ _ => rfl; map_comp _ _ := dl rfl fun _ _ => rfl
private def dR {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) :
 dP D ⊣ ca D :=
 aK
  { homEquiv := fun _ _ =>
     { toFun := fun a => a.1
       invFun := fun f =>
        { base := f
          fiber :=
           { app := fun _ => am fun e => bA e
             naturality := fun {_ _} _ => cN.{u} (fun e => bA e) } }
       left_inv := fun _ => dl rfl fun _ e => bA e, right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun {_ _ _} _ _ => dl rfl fun _ e => bA e
    homEquiv_naturality_right := fun {_ _ _} _ _ => rfl }
private def dT {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) :
 ca D ⊣ dQ D :=
 aK
  { homEquiv := fun _ _ =>
     { toFun := fun f => ⟨f,
       { app := fun _ => am fun _ => ⟨⟩,
         naturality := fun {_ _} _ => cN.{u} (fun _ => rfl) }⟩
       invFun := fun a => a.1, left_inv := fun _ => rfl
       right_inv := fun _ => dl rfl fun _ _ => rfl }
    homEquiv_naturality_left_symm := fun {_ _ _} _ _ => rfl
    homEquiv_naturality_right := fun {_ _ _} _ _ => dl rfl fun _ _ => rfl }

/-- Cocompleteness and triple adjunction. -/
theorem presheafGrothendieck_cocomplete_and_tripleAdjunction
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    (D : B ⥤ Cat.{u, u}) :
    HasColimitsOfSize.{u, u} (PresheafGrothendieck D) ∧
      ∃ (L R : B ⥤ PresheafGrothendieck D),
        (∀ X : B, L.obj X = emptyFiberObj D X) ∧
        (∀ X : B, R.obj X = unitFiberObj D X) ∧
        L.Full ∧ L.Faithful ∧ R.Full ∧ R.Faithful ∧
        Nonempty (L ⊣ PresheafGrothendieck.proj D) ∧
        Nonempty (PresheafGrothendieck.proj D ⊣ R) := by
 have a : HasColimitsOfSize.{u, u} (cc D) := ⟨fun {_ _} => ⟨fun M => ⟨⟨⟨dN D M, dO D M⟩⟩⟩⟩⟩
 have c : (dP D).FullyFaithful :=
  { preimage := fun d => d.1, map_preimage := fun _ => dl rfl fun _ e => bA e
    preimage_map := fun _ => rfl }
 have b : (dQ D).FullyFaithful :=
  { preimage := fun d => d.1, map_preimage := fun _ => dl rfl fun _ _ => rfl
    preimage_map := fun _ => rfl }
 exact ⟨a, dP D, dQ D, fun _ => rfl, fun _ => rfl, c.full, c.faithful, b.full, b.faithful,
  ⟨dR D⟩, ⟨dT D⟩⟩

private lemma dU {A E : Cat.{u, u}} {a c : A ⟶ E} (h : a = c) (K : Karoubi A) :
 (eqToHom (bq (fun b : A ⟶ E => tO (karoubiCatFunctor.map b) K) h)).f =
  a.toFunctor.map K.p ≫ eqToHom (bq (fun b : A ⟶ E => b.toFunctor.obj K.X) h) := by
 subst h; change Karoubi.Hom.f (𝟙 (tO (karoubiCatFunctor.map a) K)) = _; exact (av _).symm
private noncomputable def dV {B : Type u₁} [Category.{v₁} B] {D : B ⥤ Cat.{u, u}}
 {P Q : cc D} (a : P ⟶ Q) :
 (⟨P.1, (dh (D.obj P.1)).1.obj P.2⟩ : cc (D ⋙ ch)) ⟶
 ⟨Q.1, (dh (D.obj Q.1)).1.obj Q.2⟩ where
 base := a.1
 fiber :=
  { app := fun K => am fun y =>
     ⟨a.2.app (op K.unop.X) y.1, by
      have b := ac (a.2.naturality K.unop.p.op) y.1
      exact b.symm.trans (bq (a.2.app (op K.unop.X)) y.2)⟩
    naturality := fun {_ _} m => cN.{u} (fun y => bt
     (by exact ac (a.2.naturality m.unop.f.op) y.1)) }
private noncomputable def dW {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) :
 cc D ⥤ cc (D ⋙ ch) where
 obj P := ⟨P.1, (dh (D.obj P.1)).1.obj P.2⟩
 map a := dV a
 map_id P := dl rfl fun K y => bt (by
  let g := D ⋙ ch; have i := bq Subtype.val (dn (D := g) ⟨P.1, (dh (D.obj P.1)).1.obj P.2⟩ K y)
  refine (bq Subtype.val (cQ ((dh (D.obj P.1)).1.obj P.2) _ _)).trans (Eq.trans ?_ i.symm)
  have b := zI D P.1; let u := eqToHom (bq (fun a => a.toFunctor.obj K) (zI g P.1))
  have h : u.f = tM (D.map (𝟙 P.1)) K.p ≫ eqToHom (bq (fun a => a.toFunctor.obj K.X) b) := dU b K
  refine (dn P K.X y.1).trans ?_
  change P.2.map (eqToHom (bq (fun a => a.toFunctor.obj K.X) b)).op y.1 = P.2.map u.f.op y.1
  rw [h, dr b K.p]
  exact (bq _ y.2.symm).trans (cO P.2 _ _ y.1).symm)
 map_comp {P Q R} a ψ := dl rfl fun K y => bt (by
  let g := D ⋙ ch; have i := bq Subtype.val (dp (D := g) (dV a) (dV ψ) K y)
  refine (bq Subtype.val (cQ ((dh (D.obj R.1)).1.obj R.2) _ _)).trans (Eq.trans ?_ i.symm)
  have b := zC D a.1 ψ.1; let u := eqToHom (bq (fun c => c.toFunctor.obj K) (zC g a.1 ψ.1))
  have h : u.f = tM (D.map (a.1 ≫ ψ.1)) K.p ≫
   eqToHom (bq (fun c => c.toFunctor.obj K.X) b) := dU b K
  let t := ψ.2.app (op (tO (D.map a.1) K.X)) (a.2.app (op K.X) y.1)
  refine (dp a ψ K.X y.1).trans ?_
  change R.2.map (eqToHom (bq (fun c => c.toFunctor.obj K.X) b)).op t = R.2.map u.f.op t
  have j : R.2.map (tM (D.map ψ.1) (tM (D.map a.1) K.p)).op t = t := by
   have e := ac (a.2.naturality K.p.op) y.1
   have d := ac (ψ.2.naturality (tM (D.map a.1) K.p).op) (a.2.app (op K.X) y.1); dsimp at e d
   rw [← d, ← e, y.2]
  rw [h, dr b K.p]
  exact (bq _ j.symm).trans (cO R.2 _ _ t).symm)

/-- Fiberwise Karoubi invariance. -/
theorem presheafGrothendieck_karoubi_fibredEquivalence
    {B : Type u₁} [Category.{v₁} B] (D : B ⥤ Cat.{u, u}) :
    ∃ Φ : PresheafGrothendieck D ≌ PresheafGrothendieck (D ⋙ karoubiCatFunctor),
      IsFibredEquivalence (PresheafGrothendieck.proj D)
        (PresheafGrothendieck.proj (D ⋙ karoubiCatFunctor)) Φ := by
 let D' := D ⋙ ch; let F := dW D
 have a : F.FullyFaithful :=
  { preimage := fun {P₁ P₂} ψ =>
     { base := ψ.1
       fiber :=
        { app := fun d => am fun x =>
           (ψ.2.app (op ((toKaroubi (D.obj P₁.1)).obj d.unop)) ⟨x, cQ P₁.2 d.unop x⟩).1
          naturality := fun {d1 d2} m => cN.{u} (fun x => by
           exact bq Subtype.val (ac (ψ.2.naturality ((toKaroubi (D.obj P₁.1)).map m.unop).op)
            ⟨x, cQ P₁.2 d1.unop x⟩)) } }
    map_preimage := fun {P₁ P₂} ψ => dl rfl fun K y => bt (by
     refine (bq Subtype.val (cQ ((dh (D.obj P₂.1)).1.obj P₂.2) _ _)).trans ?_
     let e : K ⟶ (toKaroubi (D.obj P₁.1)).obj K.X :=
      ⟨K.p, by change K.p ≫ K.p ≫ 𝟙 K.X = K.p; rw [av, K.idem]⟩
     let b : (F.obj P₁).2.obj (op ((toKaroubi (D.obj P₁.1)).obj K.X)) := ⟨y.1, cQ P₁.2 K.X y.1⟩
     have l : (ψ.2.app (op K) ((F.obj P₁).2.map e.op b)).1 = P₂.2.map (tM (D.map ψ.1) K.p).op
       (ψ.2.app (op ((toKaroubi (D.obj P₁.1)).obj K.X)) b).1 :=
      bq Subtype.val (ac (ψ.2.naturality e.op) b)
     have i : (F.obj P₁).2.map e.op b = y := bt y.2
     have h : (ψ.2.app (op ((toKaroubi (D.obj P₁.1)).obj K.X)) b).1 =
      P₂.2.map (tM (D.map ψ.1) K.p).op (ψ.2.app (op K) y).1 := by
      let j : (toKaroubi (D.obj P₁.1)).obj K.X ⟶ K :=
       ⟨K.p, by change 𝟙 K.X ≫ K.p ≫ K.p = K.p; rw [au, K.idem]⟩
      have k := bq Subtype.val (ac (ψ.2.naturality j.op) y)
      have g : (F.obj P₁).2.map j.op y = b := bt y.2
      exact (bq (fun u => (ψ.2.app _ u).1) g.symm).trans k
     clear l i
     exact h.trans (ψ.2.app (op K) y).2)
    preimage_map := fun {P₁ P₂} c => dl rfl fun d x => by
     exact cQ P₂.2 (tO (D.map c.1) d) (c.2.app (op d) x) }
 have _ : F.Full := a.full; have _ : F.Faithful := a.faithful
 have _ : F.EssSurj :=
  { mem_essImage := fun Q =>
     ⟨⟨Q.1, (dh (D.obj Q.1)).2.obj Q.2⟩, ⟨dt (bF Q.1) (((dh (D.obj Q.1)).4.app Q.2) ≪≫
        bp (bq (fun c : D'.obj Q.1 ⟶ D'.obj Q.1 => c.toFunctor.op ⋙ Q.2) (zI D' Q.1).symm))⟩⟩ }
 have _ : F.IsEquivalence := {}; exact ⟨F.asEquivalence, ⟨bF _⟩⟩

private inductive dX : Type u
 | zero : dX
 | left : dX
 | right : dX
private inductive dX.Hom : dX.{u} → dX.{u} → Type u
 | id (x : dX.{u}) : dX.Hom x x
 | inl : dX.Hom .zero .left
 | inr : dX.Hom .zero .right
private abbrev dY : ar dX.{u} where
 Hom := dX.Hom; id := dX.Hom.id
 comp
  | .id _, f => f
  | f, .id _ => f
 id_comp f := by cases f <;> rfl
 comp_id f := by cases f <;> rfl
 assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
private def dZ {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 (X₀ : B) (d₀ : D.obj X₀) (Q : cc D) :
 (cj D X₀ d₀ ⟶ Q) ≃ (f : X₀ ⟶ Q.1) × Q.2.obj (op (tO (D.map f) d₀)) where
 toFun φ := ⟨φ.1, φ.2.app (op d₀) (𝟙 d₀)⟩
 invFun p := ⟨p.1, yonedaEquiv.symm p.2⟩
 left_inv φ := dl rfl fun d a => by
  have h : φ.2.app (op d) (a ≫ 𝟙 d₀) =
   Q.2.map ((tF (D.map φ.1)).map a).op (φ.2.app (op d₀) (𝟙 d₀)) :=
   ac (φ.2.naturality a.op) (𝟙 d₀)
  have h' : φ.2.app (op d) a = Q.2.map ((tF (D.map φ.1)).map a).op (φ.2.app (op d₀) (𝟙 d₀)) :=
   (bq (φ.2.app (op d)) (av a).symm).trans h
  exact (ac (Q.2.map_id _) _).trans h'.symm
 right_inv p := bu rfl (bw (by
  change Q.2.map ((tF (D.map p.1)).map (𝟙 d₀)).op p.2 = p.2; rw [af, op_id]
  exact ac (Q.2.map_id _) p.2))
private lemma e5 {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 (X₀ : B) (d₀ : D.obj X₀) {Q R : cc D}
 (a : cj D X₀ d₀ ⟶ Q) (b : Q ⟶ R) :
 dZ D X₀ d₀ R (a ≫ b) = ⟨a.1 ≫ b.1, R.2.map (eqToHom (bq (fun c => c.toFunctor.obj d₀)
    (zC D a.1 b.1))).op
    (b.2.app (op (tO (D.map a.1) d₀)) (a.2.app (op d₀) (𝟙 d₀)))⟩ :=
 bu rfl (bw (dp (P := cj D X₀ d₀) a b d₀ (𝟙 d₀)))
private lemma e6 {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) (X₀ : B) :
 IsTiny.{u} (ci D X₀) ↔ IsTiny.{u} X₀ := by
 let a : coyoneda.obj (op (ci D X₀)) ≅
  ca D ⋙ coyoneda.obj (op X₀) :=
  al (fun Q => aJ
    { toFun := fun b => b.1
      invFun := fun f =>
       { base := f
         fiber :=
          { app := fun _ => am fun e => bA e
            naturality := fun {_ _} _ => cN.{u} (fun e => bA e) } }
      left_inv := fun b => dl rfl fun _ e => bA e
      right_inv := fun _ => rfl })
   (fun _ => cN.{u} (fun _ => rfl))
 constructor
 · intro h; let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op (ci D X₀))) := h
   have _ : PreservesColimitsOfSize.{u, u} (ca D ⋙ coyoneda.obj (op X₀)) :=
    preservesColimits_of_natIso a
   have _ : PreservesColimitsOfSize.{u, u} (dP D) := (dR D).leftAdjoint_preservesColimits
   exact (bj : PreservesColimitsOfSize.{u, u} (dP D ⋙ ca D ⋙ coyoneda.obj (op X₀)))
 · intro h; let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op X₀)) := h
   have _ : PreservesColimitsOfSize.{u, u} (ca D) := (dT D).leftAdjoint_preservesColimits
   exact preservesColimits_of_natIso a.symm
private lemma e7 {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) {X₀ : B} {d₀ : D.obj X₀}
 (hT : IsTiny.{u} (cj D X₀ d₀)) :
 ck D X₀ d₀ := by
 intro W Y g e; let _ : ar dX.{u} := dY
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op (cj D X₀ d₀))) := hT
 let c : ∀ {U V : B} (h : U ⟶ V) (Q : (D.obj V)ᵒᵖ ⥤ Type u),
  (ai (D.obj U)ᵒᵖ).obj PEmpty ⟶ (tF (D.map h)).op ⋙ Q :=
  fun _ _ =>
   { app := fun _ => am fun e => bA e, naturality := fun {_ _} _ => cN.{u} (fun e => bA e) }
 let M : dX.{u} ⥤ cc D :=
  { obj := fun
     | .zero => ci D W
     | .left => ci D Y
     | .right => cj D W e
    map := fun
     | .id _ => 𝟙 _
     | .inl => ⟨g, c g _⟩
     | .inr => ⟨𝟙 W, c (𝟙 W) _⟩
    map_id := fun _ => rfl
    map_comp := fun {_ _ _} m₁ m₂ => by
     cases m₁ <;> cases m₂
     · exact (au _).symm
     · exact (au _).symm
     · exact (au _).symm
     · exact (av _).symm
     · exact (av _).symm }
 let o : cc D := cj D Y (tO (D.map g) e)
 let l : cj D W e ⟶ o := ⟨g,
   { app := fun _ => am fun q => (tF (D.map g)).map q
     naturality := fun {_ _} _ => cN.{u} (fun _ => (tF (D.map g)).map_comp _ _) }⟩
 let T : Cocone M :=
  { pt := o
    ι :=
     { app := fun
        | .zero => ⟨g, c g _⟩
        | .left => ⟨𝟙 Y, c (𝟙 Y) _⟩
        | .right => l
       naturality := fun {j₁ j2} m => by
        cases m
        · exact (au _).trans (av _).symm
        · exact dl ((av g).trans (av g).symm) fun _ z => bA z
        · exact dl ((au g).trans (av g).symm) fun _ z => bA z } }
 have t : ∀ s : Cocone M, g ≫ (s.ι.app .left).1 = (s.ι.app .right).1 := fun s => by
   have L : g ≫ (s.ι.app .left).1 = (s.ι.app .zero).1 := bq cb (s.w dX.Hom.inl)
   have K : 𝟙 W ≫ (s.ι.app .right).1 = (s.ι.app .zero).1 := bq cb (s.w dX.Hom.inr)
   exact L.trans ((au (s.ι.app .right).1).symm.trans K).symm
 have H : IsColimit T :=
  { desc := fun s =>
     have hD : D.map (s.ι.app .right).1 = D.map g ≫ D.map (s.ι.app .left).1 :=
      (bq D.map (t s).symm).trans (zC D g (s.ι.app .left).1)
     (dZ D Y (tO (D.map g) e) s.pt).symm ⟨(s.ι.app .left).1,
       s.pt.2.map (eqToHom (bq (fun a => a.toFunctor.obj e) hD.symm)).op
        ((s.ι.app .right).2.app (op e) (𝟙 e))⟩
    fac := fun s j => by
     cases j
     · exact dl (show g ≫ (s.ι.app .left).1 = (s.ι.app .zero).1 from
        bq cb (s.w dX.Hom.inl)) fun _ z => bA z
     · exact dl (au _) fun _ z => bA z
     · have G := t s
       refine dl G fun w q => by
        rw [dp]; have hnat := ac ((s.ι.app .right).2.naturality q.op) (𝟙 e)
        have hnat' : (s.ι.app .right).2.app (op w) q =
         s.pt.2.map ((tF (D.map (s.ι.app .right).1)).map q).op
          ((s.ι.app .right).2.app (op e) (𝟙 e)) :=
         (bq ((s.ι.app .right).2.app (op w)) (av q).symm).trans hnat
        refine Eq.trans ?_ hnat'.symm
        have hD : D.map g ≫ D.map (s.ι.app .left).1 = D.map (s.ι.app .right).1 :=
         (zC D g (s.ι.app .left).1).symm.trans (bq D.map G)
        let E : s.pt.2.obj (op (tO (D.map (s.ι.app .right).1) e)) :=
         (s.ι.app .right).2.app (op e) (𝟙 e)
        have x : ((dZ D Y (tO (D.map g) e) s.pt).symm ⟨(s.ι.app .left).1, s.pt.2.map
          (eqToHom (bq (fun a : D.obj W ⟶ D.obj s.pt.1 => a.toFunctor.obj e) hD)).op E⟩).2.app
         (op (tO (D.map g) w)) ((tF (D.map g)).map q) =
         s.pt.2.map ((tF (D.map (s.ι.app .left).1)).map ((tF (D.map g)).map q)).op
          (s.pt.2.map (eqToHom (bq (fun a : D.obj W ⟶ D.obj s.pt.1 => a.toFunctor.obj e) hD)).op
           E) := rfl
        refine (bq (s.pt.2.map (eqToHom _).op) (bq (s.pt.2.map (eqToHom _).op) x)).trans ?_
        have R : (tF (D.map (s.ι.app .left).1)).map ((tF (D.map g)).map q) ≫
         eqToHom (bq (fun a : D.obj W ⟶ D.obj s.pt.1 => a.toFunctor.obj e) hD) =
         eqToHom (bq (fun a : D.obj W ⟶ D.obj s.pt.1 => a.toFunctor.obj w) hD) ≫
          (tF (D.map (s.ι.app .right).1)).map q :=
         dr hD q
        refine (bq (s.pt.2.map (eqToHom _).op) (bq (s.pt.2.map (eqToHom _).op)
          ((cO s.pt.2 _ _ E).symm.trans ((bq (fun k => s.pt.2.map k.op E) R).trans
            (cO s.pt.2 _ _ E))))).trans ?_
        exact ((cR s.pt.2 _ _ _).trans (cR s.pt.2 _ _ _)).trans (cQ s.pt.2 _ _)
    uniq := fun s m X => by
     have y : m.1 = (s.ι.app .left).1 := (au m.1).symm.trans (bq cb (X .left))
     apply (dZ D Y (tO (D.map g) e) s.pt).injective; rw [aH]; have r := dm (X .right) e (𝟙 e)
     have J := dp l m e (𝟙 e); rw [J] at r
     change s.pt.2.map (eqToHom _).op (s.pt.2.map (eqToHom _).op
       (m.2.app (op (tO (D.map g) e)) ((tF (D.map g)).map (𝟙 e)))) =
      (s.ι.app .right).2.app (op e) (𝟙 e) at r
     rw [af] at r; refine bu y ?_; rcases m with ⟨mb, mf⟩; dsimp at y r ⊢; subst y; refine bw ?_
     dsimp [dZ]
     exact pmap_eq_of_eq₂ s.pt.2 _ _ r }
 have C := isColimitOfPreserves (coyoneda.obj (op (cj D X₀ d₀))) H
 let d : (cj D X₀ d₀ ⟶ cj D W e) → (cj D X₀ d₀ ⟶ o) := fun a => a ≫ l
 have b : ∀ Z : B, IsEmpty (cj D X₀ d₀ ⟶ ci D Z) := fun _ => ⟨fun a => bA (a.2.app (op d₀) (𝟙 d₀))⟩
 have p : bE d := by
  let n : Cocone (M ⋙ coyoneda.obj (op (cj D X₀ d₀))) :=
   { pt := cj D X₀ d₀ ⟶ cj D W e
     ι :=
      { app := fun
         | .zero => am fun a => bC ((b W).false a)
         | .left => am fun a => bC ((b Y).false a)
         | .right => 𝟙 _
        naturality := fun {_ _} m => by
         cases m with
         | id =>
          rename_i j; cases j
          · exact cN.{u} (fun a => bC ((b W).false a))
          · exact cN.{u} (fun a => bC ((b Y).false a))
          · exact cN.{u} (fun a => av a)
         | inl => exact cN.{u} (fun a => bC ((b W).false a))
         | inr => exact cN.{u} (fun a => bC ((b W).false a)) } }
  let i := C.desc n; have F : Function.LeftInverse i d := fun a => ac (C.fac n .right) a
  have N : Function.RightInverse i d := by
   have P : i ≫ am d = 𝟙 _ := C.hom_ext fun j => by
    cases j
    · exact cN.{u} (fun a => bC ((b W).false a))
    · exact cN.{u} (fun a => bC ((b Y).false a))
    · exact cN.{u} (fun a => bq d (F a))
   exact fun ψ => ac P ψ
  exact ⟨F.injective, N.surjective⟩
 let S := dZ D X₀ d₀ (cj D W e); let e2 := dZ D X₀ d₀ o
 have A : genericComparison D d₀ g e ∘ S = e2 ∘ d := funext fun a =>
  (bu rfl (bw (by
   have hc := dp a l d₀ (𝟙 d₀)
   change eqToHom _ ≫ (tF (D.map g)).map (a.2.app (op d₀) (𝟙 d₀)) = (a ≫ l).2.app (op d₀) (𝟙 d₀)
   exact hc.symm)))
 have h1 : bE (genericComparison D d₀ g e ∘ S) := by rw [A]; exact e2.bijective.comp p
 exact (Function.Bijective.of_comp_iff (genericComparison D d₀ g e) S.bijective).1 h1
private lemma e8 {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u}) {X₀ : B} {d₀ : D.obj X₀}
 (d0 : ck D X₀ d₀) :
 IsTiny.{u} (cj D X₀ d₀) := by
 refine ⟨fun {J _} => ⟨fun {M} => ?_⟩⟩
 suffices c1 : IsColimit ((coyoneda.obj (op (cj D X₀ d₀))).mapCocone (dN D M)) by
  exact ⟨fun hc => ⟨IsColimit.ofIsoColimit c1
   ((Cocone.functoriality M (coyoneda.obj (op (cj D X₀ d₀)))).mapIso ((dO D M).uniqueUpToIso hc))⟩⟩
 let c := dN D M; let d := dM D M; let F := M ⋙ coyoneda.obj (op (cj D X₀ d₀)); let A := colimit F
 let b : ∀ j : J, (M.obj j).1 ⟶ c.pt.1 := fun j => colimit.ι (M ⋙ ca D) j
 let R := colimit.desc F ((coyoneda.obj (op (cj D X₀ d₀))).mapCocone c)
 let i : ∀ (j : J) (e : D.obj (M.obj j).1), ((u : X₀ ⟶ (M.obj j).1) × (tO (D.map u) d₀ ⟶ e)) ≃
  ((f : X₀ ⟶ c.pt.1) × (tO (D.map f) d₀ ⟶ (tF (D.map (b j))).obj e)) :=
  fun j e => Equiv.ofBijective (genericComparison D d₀ (b j) e) (d0 (b j) e)
 let o : ∀ (f : X₀ ⟶ c.pt.1) (j : J),
  dE (tF (D.map (b j))) (M.obj j).2 (tO (D.map f) d₀) → A :=
  fun f j ⟨e, t, x⟩ =>
   let p := (i j e).symm ⟨f, t⟩
   colimit.ι F j ((dZ D X₀ d₀ (M.obj j)).symm ⟨p.1, (M.obj j).2.map p.2.op x⟩)
 have s : ∀ (f : X₀ ⟶ c.pt.1) (j : J) u v, dF (tF (D.map (b j))) (M.obj j).2 (tO (D.map f) d₀) u v →
  o f j u = o f j v := by
  rintro f j ⟨e, t, x⟩ ⟨e', α', x'⟩ ⟨U, L, hx⟩; dsimp [o] at L hx ⊢; set p' := (i j e').symm ⟨f, α'⟩
  have hp' : genericComparison D d₀ (b j) e' p' = ⟨f, α'⟩ := (i j e').apply_symm_apply _
  have K : p'.1 ≫ b j = f := bq Sigma.fst hp'
  have e4 : genericComparison D d₀ (b j) e ⟨p'.1, p'.2 ≫ U⟩ = ⟨f, t⟩ := by
   refine bu K ?_
   have Q : HEq (eqToHom (bq (fun φ => φ.toFunctor.obj d₀) (zC D p'.1 (b j))) ≫
    (tF (D.map (b j))).map p'.2) α' := (Sigma.ext_iff.1 hp').2
   have c0 : eqToHom (bq (fun φ => φ.toFunctor.obj d₀) (zC D p'.1 (b j))) ≫
    (tF (D.map (b j))).map (p'.2 ≫ U) =
    (eqToHom (bq (fun φ => φ.toFunctor.obj d₀) (zC D p'.1 (b j))) ≫
     (tF (D.map (b j))).map p'.2) ≫ (tF (D.map (b j))).map U := by
    rw [(tF (D.map (b j))).map_comp, aw]
   have G : ∀ (f0 : X₀ ⟶ c.pt.1) (hf : f0 = f) (γ : tO (D.map f0) d₀ ⟶ (tF (D.map (b j))).obj e')
    (b1 : HEq γ α'),
    HEq (γ ≫ (tF (D.map (b j))).map U) (α' ≫ (tF (D.map (b j))).map U) := by
    rintro _ rfl _ b1; rw [bx b1]
   change HEq (eqToHom _ ≫ (tF (D.map (b j))).map (p'.2 ≫ U)) t; rw [c0, L]; exact G _ K _ Q
  have W : (i j e).symm ⟨f, t⟩ = ⟨p'.1, p'.2 ≫ U⟩ := (i j e).injective ((aH _ _).trans e4.symm)
  rw [W, hx, ← c8, ← op_comp]
 let a2 : ∀ f : X₀ ⟶ c.pt.1, J ⥤ Type u := fun f => d ⋙
   (bM (D.obj c.pt.1)ᵒᵖ (Type u)).obj (op (tO (D.map f) d₀))
 let m : ∀ f : X₀ ⟶ c.pt.1, Cocone (a2 f) := fun f =>
  { pt := A
    ι :=
     { app := fun j => am (Quot.lift (o f j) (s f j))
       naturality := fun {j₁ j2} w => by
        ext q; refine Quot.inductionOn q fun ⟨e, t, x⟩ => ?_
        have T := (D.map_comp (M.map w).1 (b j2)).symm.trans (bq D.map (colimit.w (M ⋙ ca D) w))
        have c2 : (d.map w).app (op (tO (D.map f) d₀))
         (Quot.mk _ ⟨e, t, x⟩) = Quot.mk _ ⟨tO (D.map (M.map w).1) e,
          t ≫ eqToHom (bq (fun n => n.toFunctor.obj e) T.symm),
          (M.map w).2.app (op e) x⟩ := by
         have f1 := di T (dG (tF (D.map (b j2))) (M.obj j2).2) e
          ((dH (tF (D.map (b j2))) (M.obj j2).2).app
           (op (tO (D.map (M.map w).1) e)) ((M.map w).2.app (op e) x))
         refine (bq ((dG (tF (D.map (b j2))) (M.obj j2).2).map t.op) f1).trans ?_
         exact bq (fun k => Quot.mk (dF (tF (D.map (b j2))) (M.obj j2).2 (tO (D.map f) d₀))
          ⟨tO (D.map (M.map w).1) e, t ≫ k, (M.map w).2.app (op e) x⟩)
          (av _)
        refine (bq (Quot.lift (o f j2) (s f j2)) c2).trans ?_; set p := (i j₁ e).symm ⟨f, t⟩
        have hp : genericComparison D d₀ (b j₁) e p = ⟨f, t⟩ := (i j₁ e).apply_symm_apply _
        have K : p.1 ≫ b j₁ = f := bq Sigma.fst hp
        have b2 : (M.map w).1 ≫ b j2 = b j₁ := colimit.w (M ⋙ ca D) w
        have hd : D.map (M.map w).1 ≫ D.map (b j2) = D.map (b j₁) := by rw [← D.map_comp, b2]
        let e2 : D.obj (M.obj j2).1 := tO (D.map (M.map w).1) e
        let H : tO (D.map f) d₀ ⟶ (tF (D.map (b j2))).obj e2 :=
         t ≫ eqToHom (bq (fun n => n.toFunctor.obj e) hd.symm)
        let p₂ : (u : X₀ ⟶ (M.obj j2).1) × (tO (D.map u) d₀ ⟶ e2) := ⟨p.1 ≫ (M.map w).1,
          eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (M.map w).1)) ≫
           (tF (D.map (M.map w).1)).map p.2⟩
        have Z : genericComparison D d₀ (b j2) e2 p₂ = ⟨f, H⟩ := by
         have e0 : p₂.1 ≫ b j2 = f := by dsimp [p₂]; rw [aw, b2, K]
         refine bu e0 ?_
         have Q : HEq (genericComparison D d₀ (b j₁) e p).2 t := (Sigma.ext_iff.1 hp).2
         dsimp [genericComparison, p₂, H, e2] at Q ⊢
         clear_value p p₂ H
         clear c2 hp e0; subst K; have V := bx Q
         subst V
         have c3 : (tF (D.map (b j2))).map
          (eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (M.map w).1)) ≫
           (tF (D.map (M.map w).1)).map p.2) =
          eqToHom (bq (tO (D.map (b j2)))
           (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (M.map w).1))) ≫
           (tF (D.map (b j2))).map ((tF (D.map (M.map w).1)).map p.2) :=
          ((tF (D.map (b j2))).map_comp _ _).trans (bq (· ≫ _) (bn (tF (D.map (b j2))) _))
         have a1 : (tF (D.map (b j2))).map ((tF (D.map (M.map w).1)).map p.2) =
          eqToHom (bq (fun n => n.toFunctor.obj (tO (D.map p.1) d₀)) hd) ≫
           (tF (D.map (b j₁))).map p.2 ≫
           eqToHom (bq (fun n => n.toFunctor.obj e) hd.symm) := by
          change (tF (D.map (M.map w).1 ≫ D.map (b j2))).map p.2 = _
          generalize D.map (b j₁) = ρ0 at hd; subst hd; exact ((au _).trans (av _)).symm
         have hA := (bq (tO (D.map (b j2)))
          (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (M.map w).1))).trans
          ((bq (fun n => n.toFunctor.obj (tO (D.map p.1) d₀)) hd).trans
           (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (b j₁))).symm)
         have f2 : (tF (D.map (b j2))).map
          (eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D p.1 (M.map w).1)) ≫
           (tF (D.map (M.map w).1)).map p.2) =
          eqToHom hA ≫ ((eqToHom (bq (fun n => n.toFunctor.obj d₀)
           (zC D p.1 (b j₁))) ≫ (tF (D.map (b j₁))).map p.2) ≫
           eqToHom (bq (fun n => n.toFunctor.obj e) hd.symm)) := by
          rw [c3, a1]; simp only [aw, bk]
         refine (c9 _ _ _).2 ?_; rw [f2]; exact (c9 _ _ _).2 HEq.rfl
        have N : (i j2 e2).symm ⟨f, H⟩ = p₂ := (i j2 e2).injective ((aH _ _).trans Z.symm)
        change o f j2 ⟨e2, H, (M.map w).2.app (op e) x⟩ = o f j₁ ⟨e, t, x⟩; dsimp [o]; rw [N]
        have d2 := ac (colimit.w F w) ((dZ D X₀ d₀ (M.obj j₁)).symm
          ⟨p.1, (M.obj j₁).2.map p.2.op x⟩)
        dsimp [F] at d2; rw [← d2]; congr 1; apply (dZ D X₀ d₀ (M.obj j2)).injective; rw [aH, e5]
        refine bu rfl (bw ?_)
        have h1 : (M.obj j₁).2.map ((tF (D.map p.1)).map (𝟙 d₀)).op
         ((M.obj j₁).2.map p.2.op x) = (M.obj j₁).2.map p.2.op x :=
         (bq (fun k => (M.obj j₁).2.map k.op _)
          ((tF (D.map p.1)).map_id d₀)).trans (cQ (M.obj j₁).2 _ _)
        exact (cO (M.obj j2).2 _ _ _).trans (bq ((M.obj j2).2.map (eqToHom _).op)
          ((ac ((M.map w).2.naturality p.2.op) x).symm.trans (bq ((M.map w).2.app _) h1.symm))) } }
 let l : ∀ f : X₀ ⟶ c.pt.1, IsColimit (((bM (D.obj c.pt.1)ᵒᵖ (Type u)).obj
   (op (tO (D.map f) d₀))).mapCocone (colimit.cocone d)) :=
  fun f => by
   have _ : ∀ k, HasColimit (d.flip.obj k) := fun _ => bj
   exact @isColimitOfPreserves _ _ _ _ _ _ d
    ((bM (D.obj c.pt.1)ᵒᵖ (Type u)).obj (op (tO (D.map f) d₀))) _
    (colimit.isColimit d)
    (evaluation_preservesColimit d (op (tO (D.map f) d₀)))
 let C : (cj D X₀ d₀ ⟶ c.pt) → A := fun h =>
  let p := dZ D X₀ d₀ c.pt h
  (l p.1).desc (m p.1) p.2
 have a0 : Function.LeftInverse C R := by
  intro a; obtain ⟨j, g, rfl⟩ := Types.jointly_surjective' a
  have hψ : R (colimit.ι F j g) = g ≫ c.ι.app j := ac (colimit.ι_desc
    ((coyoneda.obj (op (cj D X₀ d₀))).mapCocone c) j) g
  rw [hψ]; dsimp [C]; rw [e5]; dsimp [c, dN]
  have hnat := ac (zN (colimit.ι d j)
    (eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D g.1 (b j)))).op)
   (Quot.mk _ ⟨tO (D.map g.1) d₀, 𝟙 _, g.2.app (op d₀) (𝟙 d₀)⟩)
  have hnat' : (colimit d).map (eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D g.1 (b j)))).op
   ((colimit.ι d j).app (op (tO (D.map (b j)) (tO (D.map g.1) d₀)))
    (Quot.mk _ ⟨tO (D.map g.1) d₀, 𝟙 _, g.2.app (op d₀) (𝟙 d₀)⟩)) =
   (colimit.ι d j).app (op (tO (D.map (g.1 ≫ b j)) d₀)) (Quot.mk _ ⟨tO (D.map g.1) d₀,
     eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D g.1 (b j))),
     g.2.app (op d₀) (𝟙 d₀)⟩) :=
   hnat.symm.trans (bq (fun k => (colimit.ι d j).app _ (Quot.mk _ ⟨_, k, _⟩)) (av _))
  refine (bq (fun q => (l (g.1 ≫ b j)).desc (m (g.1 ≫ b j)) q) hnat').trans ?_
  have E := ac ((l (g.1 ≫ b j)).fac (m (g.1 ≫ b j)) j) (Quot.mk _ ⟨tO (D.map g.1) d₀,
    eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D g.1 (b j))),
    g.2.app (op d₀) (𝟙 d₀)⟩)
  refine E.trans ?_
  have e3 : (i j (tO (D.map g.1) d₀)).symm ⟨g.1 ≫ b j,
    eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D g.1 (b j)))⟩ =
   ⟨g.1, 𝟙 _⟩ :=
   (i j _).injective ((aH _ _).trans (bu rfl (bw ((bq (_ ≫ ·) ((tF (D.map (b j))).map_id _)).trans
     (av _)).symm)))
  exact bq (colimit.ι F j) ((bq (fun p : (u : X₀ ⟶ (M.obj j).1) ×
    (tO (D.map u) d₀ ⟶ (tF (D.map g.1)).obj d₀) =>
    (dZ D X₀ d₀ (M.obj j)).symm ⟨p.1, (M.obj j).2.map p.2.op (g.2.app (op d₀) (𝟙 d₀))⟩) e3).trans
    ((bq (fun y => (dZ D X₀ d₀ (M.obj j)).symm ⟨g.1, y⟩) (cQ (M.obj j).2 _ _)).trans
     ((dZ D X₀ d₀ (M.obj j)).symm_apply_apply g)))
 have P : Function.RightInverse C R := by
  intro h; apply (dZ D X₀ d₀ c.pt).injective; set p := dZ D X₀ d₀ c.pt h
  change dZ D X₀ d₀ c.pt (R ((l p.1).desc (m p.1) p.2)) = p
  obtain ⟨j, q, hq⟩ := Types.jointly_surjective _ (l p.1) p.2
  have S : p = ⟨p.1, (colimit.ι d j).app _ q⟩ := bu rfl (bw hq.symm); rw [← hq]
  have E : (l p.1).desc (m p.1) ((colimit.ι d j).app _ q) =
   (m p.1).ι.app j q := ac ((l p.1).fac (m p.1) j) q
  change dZ D X₀ d₀ c.pt (R ((l p.1).desc (m p.1) ((colimit.ι d j).app _ q))) = p
  refine (bq (fun z => dZ D X₀ d₀ c.pt (R z)) E).trans (Eq.trans ?_ S.symm)
  refine Quot.inductionOn q fun ⟨e, t, x⟩ => ?_
  dsimp [m, o]; set r := (i j e).symm ⟨p.1, t⟩
  have hr : genericComparison D d₀ (b j) e r = ⟨p.1, t⟩ := (i j e).apply_symm_apply _
  have Y : r.1 ≫ b j = p.1 := bq Sigma.fst hr
  have hψ : R (colimit.ι F j ((dZ D X₀ d₀ (M.obj j)).symm ⟨r.1, (M.obj j).2.map r.2.op x⟩)) =
   (dZ D X₀ d₀ (M.obj j)).symm ⟨r.1, (M.obj j).2.map r.2.op x⟩ ≫ c.ι.app j :=
   ac (colimit.ι_desc ((coyoneda.obj (op (cj D X₀ d₀))).mapCocone c) j) _
  refine (bq (dZ D X₀ d₀ c.pt) hψ).trans ?_; rw [e5]; refine bu Y ?_
  have X : HEq (genericComparison D d₀ (b j) e r).2 t := (Sigma.ext_iff.1 hr).2
  have d1 : ((dZ D X₀ d₀ (M.obj j)).symm ⟨r.1, (M.obj j).2.map r.2.op x⟩).2.app (op d₀) (𝟙 d₀) =
   (M.obj j).2.map r.2.op x := by
   change (M.obj j).2.map ((tF (D.map r.1)).map (𝟙 d₀)).op ((M.obj j).2.map r.2.op x) = _
   rw [(tF (D.map r.1)).map_id d₀]; exact cQ (M.obj j).2 _ _
  dsimp [genericComparison, c, dN] at X ⊢; rw [d1]; clear S E hr hψ d1
  clear_value r
  have e1 : p.1 = r.1 ≫ b j := Y.symm; generalize p.1 = pf at t Y e1 X ⊢; subst e1; have L := bx X
  subst L; refine bw ?_
  have hnat := ac (zN (colimit.ι d j)
   (eqToHom (bq (fun n => n.toFunctor.obj d₀) (zC D r.1 (b j)))).op)
   (Quot.mk _ ⟨tO (D.map r.1) d₀, 𝟙 _, (M.obj j).2.map r.2.op x⟩)
  refine hnat.symm.trans (bq ((colimit.ι d j).app _) ?_)
  let a3 := dF (tF (D.map (b j))) (M.obj j).2
   (tO (D.map (r.1 ≫ b j)) d₀)
  exact (bq (fun k => Quot.mk a3 ⟨tO (D.map r.1) d₀, k, (M.obj j).2.map r.2.op x⟩)
   (av _)).trans (@bz _ a3 _ _ ⟨r.2, rfl, rfl⟩).symm
 have _ : IsIso ((colimit.isColimit F).desc ((coyoneda.obj (op (cj D X₀ d₀))).mapCocone c)) :=
  (bW R).2 ⟨a0.injective, P.surjective⟩
 exact IsColimit.ofPointIso (colimit.isColimit F)
private def e9 {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) (X : B)
 (P : (D.obj X)ᵒᵖ ⥤ Type u) : P ⟶ (tF (D.map (𝟙 X))).op ⋙ P :=
 eqToHom (bq (fun a : D.obj X ⟶ D.obj X => a.toFunctor.op ⋙ P) (zI D X).symm)
private noncomputable def ed {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 (T : cc D) : WithInitial T.2.Elementsᵒᵖ ⥤ cc D where
 obj
  | .star => ci D T.1
  | .of z => ⟨T.1, (cW T.2).obj z⟩
 map {j₁ h} m := match j₁, h, m with
  | .star, .star, _ => 𝟙 (ci D T.1)
  | .star, .of _, _ =>
   ⟨𝟙 T.1,
    { app := fun _ => am fun e => bA e
      naturality := fun {_ _} _ => by exact cN.{u} (fun e => bA e) }⟩
  | .of _, .star, m => bA m
  | .of _, .of c, m =>
   ⟨𝟙 T.1, (cW T.2).map (WithInitial.incl.preimage m) ≫ e9 D T.1 ((cW T.2).obj c)⟩
 map_id j := by
  rcases j with z | _
  · refine dl rfl fun d x => ?_
    have i : WithInitial.incl.preimage (𝟙 (WithInitial.of z)) = 𝟙 z :=
     WithInitial.incl.map_injective
      ((WithInitial.incl.map_preimage _).trans (WithInitial.incl.map_id z).symm)
    refine (bq (((cW T.2).obj z).map (eqToHom _).op) ((bq (fun k => (e9 D T.1 _).app (op d)
      (((cW T.2).map k).app (op d) x)) i).trans
      ((bq ((e9 D T.1 _).app (op d)) (ac (ak (zI (cW T.2) z) (op d)) x)).trans
       (di (zI D T.1).symm _ d x)))).trans
     ((cR ((cW T.2).obj z) _ _ x).trans (dn ⟨T.1, (cW T.2).obj z⟩ d x).symm)
  · rfl
 map_comp {j₁ h p} m₁ m₂ := by
  rcases j₁ with o | _ <;> rcases h with c | _ <;> rcases p with b | _
  · refine dl (au _).symm fun d x => ?_
    let a := cW T.2
    have i : WithInitial.incl.preimage (m₁ ≫ m₂) =
     WithInitial.incl.preimage m₁ ≫ WithInitial.incl.preimage m₂ :=
     WithInitial.incl.map_injective ((WithInitial.incl.map_preimage _).trans
      ((WithInitial.incl.map_comp _ _).trans (bs (· ≫ ·)
       (WithInitial.incl.map_preimage m₁) (WithInitial.incl.map_preimage m₂))).symm)
    have s : ((a.map (WithInitial.incl.preimage (m₁ ≫ m₂)) ≫ e9 D T.1 (a.obj b)).app (op d)) x =
     (a.obj b).map (eqToHom (bq (fun g => g.toFunctor.obj d)
      (zI D T.1))).op ((a.map (WithInitial.incl.preimage m₂)).app (op d)
      ((a.map (WithInitial.incl.preimage m₁)).app (op d) x)) :=
     (di (zI D T.1).symm (a.obj b) d _).trans (bq _ (ac (ak
       ((bq a.map i).trans (zC a _ _)) (op d)) x))
    have r := dp (D := D) (P := ⟨T.1, a.obj o⟩) (Q := ⟨T.1, a.obj c⟩) (R := ⟨T.1, a.obj b⟩)
     ⟨𝟙 T.1, a.map (WithInitial.incl.preimage m₁) ≫ e9 D T.1 (a.obj c)⟩
     ⟨𝟙 T.1, a.map (WithInitial.incl.preimage m₂) ≫ e9 D T.1 (a.obj b)⟩ d x
    have q := ac ((a.map (WithInitial.incl.preimage m₂)).naturality
      (eqToHom (bq (fun g => g.toFunctor.obj d) (zI D T.1))).op)
     ((a.map (WithInitial.incl.preimage m₁)).app (op d) x)
    refine (bq ((a.obj b).map (eqToHom _).op) s).trans (Eq.trans ?_ r.symm)
    refine (cR (a.obj b) _ _ _).trans ?_
    have n := di (zI D T.1).symm (a.obj c) d ((a.map (WithInitial.incl.preimage m₁)).app (op d) x)
    have l := di (zI D T.1).symm (a.obj b) (tO (D.map (𝟙 T.1)) d)
     ((a.map (WithInitial.incl.preimage m₂)).app _ ((e9 D T.1 (a.obj c)).app (op d)
       ((a.map (WithInitial.incl.preimage m₁)).app (op d) x)))
    refine Eq.trans ?_ (bq ((a.obj b).map (eqToHom _).op)
     (l.trans (bq ((a.obj b).map (eqToHom _).op)
      ((bq ((a.map (WithInitial.incl.preimage m₂)).app _) n).trans q)))).symm
    exact ((bq ((a.obj b).map (eqToHom _).op) (cR (a.obj b) _ _ _)).trans (cR (a.obj b) _ _ _)).symm
  · exact bA m₂
  · exact bA m₁
  · exact bA m₁
  · exact dl (au _).symm fun _ e => bA e
  · exact bA m₂
  · exact dl (au _).symm fun _ e => bA e
  · exact dl (au _).symm fun _ e => bA e
private noncomputable def ee {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 (T : cc D) : Cocone (ed D T) where
 pt := T
 ι :=
  { app := fun
     | .star => ⟨𝟙 T.1,
      { app := fun _ => am fun e => bA e
        naturality := fun {_ _} _ => by
         exact cN.{u} (fun e => bA e) }⟩
     | .of z => ⟨𝟙 T.1, (cX T.2).ι.app z ≫ e9 D T.1 T.2⟩
    naturality := fun {j₁ k} m => by
     rcases j₁ with h | _ <;> rcases k with g | _
     · refine dl ((au _).trans (av _).symm) fun d x => ?_
       refine (bq (T.2.map (eqToHom _).op) (dp ((ed D T).map m)
        ⟨𝟙 T.1, (cX T.2).ι.app g ≫ e9 D T.1 T.2⟩
        d x)).trans ((cR T.2 _ _ _).trans ?_)
       have o := di (zI D T.1).symm ((cW T.2).obj g) d
        (((cW T.2).map (WithInitial.incl.preimage m)).app (op d) x)
       have n := di (zI D T.1).symm T.2 (tO (D.map (𝟙 T.1)) d)
       have l := ac (((cX T.2).ι.app g).naturality
         (eqToHom (bq (fun j => j.toFunctor.obj d) (zI D T.1))).op)
        (((cW T.2).map (WithInitial.incl.preimage m)).app (op d) x)
       have i := ac (ak ((cX T.2).w (WithInitial.incl.preimage m)) (op d)) x
       exact (bq (T.2.map (eqToHom _).op) ((n _).trans (bq (T.2.map (eqToHom _).op)
         ((bq (((cX T.2).ι.app g).app _) o).trans l)))).trans
        (((bq (T.2.map (eqToHom _).op) (cR T.2 _ _ _)).trans (cR T.2 _ _ _)).trans
         ((bq (T.2.map (eqToHom _).op) i).trans (let c : (ed D T).obj (.of h) ⟶ T :=
           ⟨𝟙 T.1, (cX T.2).ι.app h ≫ e9 D T.1 T.2⟩
          let a := bq (fun b => tO (D.map b) d)
           (av (𝟙 T.1))
          (cR T.2 a _ _).symm.trans ((bq (T.2.map (eqToHom a).op) (di (zI D T.1).symm T.2 d
             (((cX T.2).ι.app h).app (op d) x)).symm).trans
            (dm (av c).symm d x)))))
     · exact bA m
     · exact dl ((au _).trans (av _).symm) fun _ e => bA e
     · exact dl ((au _).trans (av _).symm) fun _ e => bA e }
private lemma eh {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
 (D : B ⥤ Cat.{u, u}) (T : cc D) (hT : IsTiny.{u} T)
 (K : D.obj T.1) (L : T.2.obj (op K)) :
 ∃ d₀ : D.obj T.1, bD (Retract T (cj D T.1 d₀)) := by
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op T)) := hT; let a := cY T.2
 let M := ed D T; let o := ee D T
 have h : ∀ (s : Cocone M) (z : T.2.Elementsᵒᵖ),
  (s.ι.app (.of z)).1 = (s.ι.app .star).1 := fun s z =>
  (au _).symm.trans (bq cb (s.w (WithInitial.starInitial.to (WithInitial.of z))))
 let c : ∀ s : Cocone M, Cocone (cW T.2) := fun s =>
  { pt := (tF (D.map (s.ι.app .star).1)).op ⋙ s.pt.2
    ι :=
     { app := fun z => (s.ι.app (.of z)).2 ≫
        eqToHom (bq (fun b => (tF (D.map b)).op ⋙ s.pt.2) (h s z))
       naturality := fun {z1 z2} w => aj (funext fun d => cN.{u} (fun x => by
        have F := (bq (s.pt.2.map (eqToHom _).op) (dp (M.map (WithInitial.incl.map w))
          (s.ι.app (.of z2)) d.unop x)).symm.trans
         (dm (s.w (WithInitial.incl.map w)) d.unop x)
        have q := ac ((s.ι.app (.of z2)).2.naturality
         (eqToHom (bq (fun g => g.toFunctor.obj d.unop) (zI D T.1))).op)
         (((cW T.2).map w).app d x)
        refine (dk (h s z2) s.pt.2 d.unop _).trans ?_
        have H : (s.ι.app (.of z2)).2.app (op (tO (D.map (𝟙 T.1)) d.unop))
         ((e9 D T.1 _).app (op d.unop) (((cW T.2).map
           (WithInitial.incl.preimage (WithInitial.incl.map w))).app d x)) =
         s.pt.2.map ((D.map (s.ι.app (.of z2)).1).toFunctor.map
          (eqToHom (bq (fun g => g.toFunctor.obj d.unop) (zI D T.1)))).op
          ((s.ι.app (.of z2)).2.app d (((cW T.2).map w).app d x)) :=
         (bq ((s.ι.app (.of z2)).2.app _) ((bq ((e9 D T.1 _).app (op d.unop)) (ac (ak (bq
            (cW T.2).map
            (WithInitial.incl.preimage_map w)) d) x)).trans
           (di (zI D T.1).symm _ d.unop _))).trans q
        have t := bq (fun k => s.pt.2.map k.op
         ((s.ι.app (.of z2)).2.app d (((cW T.2).map w).app d x)))
         (bn (D.map (s.ι.app (.of z2)).1).toFunctor
          (bq (fun g => g.toFunctor.obj d.unop) (zI D T.1)))
        have p := (bq (fun b => tO (D.map b) d.unop)
         (h s z2).symm).trans (bq (D.map (s.ι.app (.of z2)).1).toFunctor.obj
          (bq (fun g => g.toFunctor.obj d.unop) (zI D T.1)).symm)
        have hsf' := (H.trans t).symm.trans (pmap_eq_of_eq₂ s.pt.2 _ _ F)
        exact ((cR s.pt.2 p _ _).symm.trans ((bq (s.pt.2.map (eqToHom p).op) hsf').trans
          (cR s.pt.2 p _ _))).trans
         (dk (h s z1) s.pt.2 d.unop ((s.ι.app (.of z1)).2.app d x)).symm)) } }
 have C : IsColimit o :=
  { desc := fun s => ⟨(s.ι.app .star).1, a.desc (c s)⟩
    fac := fun s j => by
     rcases j with z | _
     · refine dl ((au _).trans (h s z).symm) fun d x => ?_
       refine (bq (s.pt.2.map (eqToHom _).op)
        (dp (o.ι.app (.of z)) ⟨(s.ι.app .star).1, a.desc (c s)⟩
         d x)).trans ((cR s.pt.2 _ _ _).trans ?_)
       have q := ac ((a.desc (c s)).naturality
        (eqToHom (bq (fun g => g.toFunctor.obj d) (zI D T.1))).op)
        (((cX T.2).ι.app z).app (op d) x)
       have hf := (ac (ak (a.fac (c s) z) (op d)) x).trans (dk (h s z) s.pt.2 d _)
       have hn' := (show (a.desc (c s)).app (op (tO (D.map (𝟙 T.1)) d))
        (T.2.map (eqToHom (bq (fun g => g.toFunctor.obj d) (zI D T.1))).op
         (((cX T.2).ι.app z).app (op d) x)) =
        s.pt.2.map (tM (D.map (s.ι.app .star).1)
         (eqToHom (bq (fun g => g.toFunctor.obj d) (zI D T.1)))).op
         ((a.desc (c s)).app (op d) (((cX T.2).ι.app z).app (op d) x)) from q).trans
        (bq (fun k => s.pt.2.map k.op ((a.desc (c s)).app (op d) (((cX T.2).ι.app z).app (op d) x)))
         (bn (tF (D.map (s.ι.app .star).1)) (bq (fun g => g.toFunctor.obj d) (zI D T.1))))
       exact (bq (s.pt.2.map (eqToHom _).op) ((bq ((a.desc (c s)).app _) (di (zI D T.1).symm T.2 d
          (((cX T.2).ι.app z).app (op d) x))).trans hn')).trans
        ((cR s.pt.2 _ _ _).trans ((bq (s.pt.2.map (eqToHom _).op) hf).trans
          ((cR s.pt.2 _ _ _).trans (cQ s.pt.2 _ _))))
     · exact dl (au _) fun _ e => bA e
    uniq := fun s m J => by
     have n : m.1 = (s.ι.app .star).1 := (au m.1).symm.trans (bq cb (J .star))
     refine dl n fun d x => ?_
     suffices A : m.2 ≫ eqToHom (bq (fun b => (tF (D.map b)).op ⋙ s.pt.2) n) = a.desc (c s) from
      (dk n s.pt.2 d (m.2.app (op d) x)).symm.trans (ac (ak A (op d)) x)
     refine a.hom_ext fun z => aj (funext fun l => cN.{u} (fun y => ?_))
     have E := (bq (s.pt.2.map (eqToHom _).op) (dp (o.ι.app (.of z)) m l.unop y)).symm.trans
      (dm (J (.of z)) l.unop y)
     have q := ac (m.2.naturality (eqToHom (bq (fun g => g.toFunctor.obj l.unop) (zI D T.1))).op)
      (((cX T.2).ι.app z).app l y)
     have G := ac (ak (a.fac (c s) z) l) y
     refine (dk n s.pt.2 l.unop _).trans
      (Eq.trans ?_ ((dk (h s z) s.pt.2 l.unop _).symm.trans G.symm))
     have H := ((bq (m.2.app _) (di (zI D T.1).symm T.2 l.unop (((cX T.2).ι.app z).app l y))).trans
      (show m.2.app (op (tO (D.map (𝟙 T.1)) l.unop))
       (T.2.map (eqToHom (bq (fun g => g.toFunctor.obj l.unop)
        (zI D T.1))).op (((cX T.2).ι.app z).app l y)) =
       s.pt.2.map (tM (D.map m.1) (eqToHom (bq (fun g => g.toFunctor.obj l.unop) (zI D T.1)))).op
        (m.2.app l (((cX T.2).ι.app z).app l y)) from q)).trans
      (bq (fun k => s.pt.2.map k.op (m.2.app l (((cX T.2).ι.app z).app l y))) (bn (tF (D.map m.1))
        (bq (fun g => g.toFunctor.obj l.unop) (zI D T.1))))
     have p := (bq (fun b => tO (D.map b) l.unop) n.symm).trans (bq (tO (D.map m.1))
       (bq (fun g => g.toFunctor.obj l.unop) (zI D T.1)).symm)
     have hzf' := H.symm.trans (pmap_eq_of_eq₂ s.pt.2 _ _ E)
     exact (cR s.pt.2 p _ _).symm.trans ((bq (s.pt.2.map (eqToHom p).op) hzf').trans
       (cR s.pt.2 p _ _)) }
 obtain ⟨j, s, N⟩ := Types.jointly_surjective _ (isColimitOfPreserves (coyoneda.obj (op T)) C) (𝟙 T)
 rcases j with z | _
 · exact ⟨z.unop.1.unop, ⟨{ i := s, r := o.ι.app (.of z), retract := N }⟩⟩
 · exact bA (s.2.app (op K) L)

/-- Classification of tiny objects in `PresheafGrothendieck D`. -/
theorem presheafGrothendieck_isTiny_classification
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    (D : B ⥤ Cat.{u, u}) :
    (∀ X₀ : B, IsTiny.{u} (emptyFiberObj D X₀) ↔ IsTiny.{u} X₀) ∧
    (∀ (X₀ : B) (d₀ : D.obj X₀),
      IsTiny.{u} (fiberYonedaObj D X₀ d₀) ↔ IsGenericElement D X₀ d₀) ∧
    (∀ T : PresheafGrothendieck D, IsTiny.{u} T →
      (Nonempty (T ≅ emptyFiberObj D T.base) ∧ IsTiny.{u} T.base) ∨
        ∃ d₀ : D.obj T.base, Nonempty (Retract T (fiberYonedaObj D T.base d₀))) := by
 refine ⟨e6 D, fun X₀ d₀ => ⟨e7 D, e8 D⟩, ?_⟩
 intro T hT
 by_cases hemp : ∃ d : D.obj T.1, bD (T.2.obj (op d))
 · obtain ⟨g, ⟨c⟩⟩ := hemp; exact Or.inr (eh D T hT g c)
 · left
   have a : ∀ d : D.obj T.1, IsEmpty (T.2.obj (op d)) := fun d => ⟨fun x => hemp ⟨d, ⟨x⟩⟩⟩
   have b : T ≅ ci D T.1 := dt (bF T.1) (al (fun d => aJ
      { toFun := fun x => ((a d.unop).false x).elim, invFun := fun e => bA e
        left_inv := fun x => ((a d.unop).false x).elim
        right_inv := fun e => bA e })
     (fun _ => by ext x; exact ((a _).false x).elim))
   exact ⟨⟨b⟩, (e6 D T.1).1 (cS b hT)⟩

/-! ## Section 3. Complete characterization (answer to MathOverflow 414012) -/

/-- A displayed-familial presentation of a diagram `D : B ⥤ Cat.{u, u}`: a `u`-small indexing
category `Idx`, an arity functor `arity : Idx ⥤ B`, and a coherent pseudonatural equivalence
`CostructuredArrow arity X ≌ D.obj X`. -/
structure DisplayedFamilialPresentation {B : Type u₁} [Category.{u} B]
    (D : B ⥤ Cat.{u, u}) : Type (max u₁ (u + 1)) where
  Idx : Type u
  [instCategoryIdx : SmallCategory Idx]
  arity : Idx ⥤ B
  equiv : ∀ X : B, CostructuredArrow arity X ≌ D.obj X
  mapIso : ∀ ⦃X Y : B⦄ (f : X ⟶ Y),
    (equiv X).functor ⋙ (D.map f).toFunctor ≅ CostructuredArrow.map f ⋙ (equiv Y).functor
  mapIso_id : ∀ (X : B) (a : CostructuredArrow arity X),
    (mapIso (𝟙 X)).hom.app a =
      eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj X ↦
        φ.toFunctor.obj ((equiv X).functor.obj a)) (D.map_id X)) ≫
        (equiv X).functor.map (eqToHom CostructuredArrow.map_id.symm)
  mapIso_comp : ∀ ⦃X Y Z : B⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (a : CostructuredArrow arity X),
    (mapIso (f ≫ g)).hom.app a =
      eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj Z ↦
        φ.toFunctor.obj ((equiv X).functor.obj a)) (D.map_comp f g)) ≫
        (D.map g).toFunctor.map ((mapIso f).hom.app a) ≫
        (mapIso g).hom.app ((CostructuredArrow.map f).obj a) ≫
        (equiv Z).functor.map (eqToHom CostructuredArrow.map_comp.symm)

private abbrev cl := @DisplayedFamilialPresentation

/-- The `SmallCategory` instance carried by `P.Idx` for a displayed-familial presentation `P`. -/
instance instSmallCategoryPresentationIdx {B : Type u₁} [Category.{u} B]
    {D : B ⥤ Cat.{u, u}} (P : DisplayedFamilialPresentation D) : SmallCategory P.Idx :=
  P.instCategoryIdx

/-- A functor `q : A ⥤ B` is a Street discrete fibration (essential discrete fibration). -/
def IsStreetDiscreteFibration {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (q : A ⥤ B) : Prop :=
  q.Faithful ∧
    ∀ (a₂ : A) ⦃j₁ : B⦄ (m : j₁ ⟶ q.obj a₂),
      (∃ (a₁ : A) (σ : q.obj a₁ ≅ j₁) (α : a₁ ⟶ a₂), q.map α = σ.hom ≫ m) ∧
        ∀ (a₁ a₁' : A) (σ : q.obj a₁ ≅ j₁) (σ' : q.obj a₁' ≅ j₁)
          (α : a₁ ⟶ a₂) (α' : a₁' ⟶ a₂),
          q.map α = σ.hom ≫ m → q.map α' = σ'.hom ≫ m →
            ∃ τ : a₁ ≅ a₁', τ.hom ≫ α' = α ∧ q.map τ.hom = σ.hom ≫ σ'.inv

private abbrev cm := @IsStreetDiscreteFibration

/-- Equivalence relation identifying two objects of the essential fiber of `(D.map (hT.from
X)).toFunctor` over `j : D.obj T`. -/
inductive EssentialFiberRel {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) (X : B) :
    ((a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)) →
    ((a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)) → Prop
  | mk {p₁ p₂ : (a : D.obj X) × ((D.map (hT.from X)).toFunctor.obj a ≅ j)}
      (τ : p₁.1 ≅ p₂.1)
      (comm : (D.map (hT.from X)).toFunctor.map τ.hom ≫ p₂.2.hom = p₁.2.hom) :
      EssentialFiberRel D hT j X p₁ p₂

/-- The set of isomorphism classes in the essential fiber of `(D.map (hT.from X)).toFunctor`
over `j : D.obj T`. -/
def EssentialFiber {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) (X : B) : Type u :=
  Quot (EssentialFiberRel D hT j X)

/-- Action of a morphism `f : X ⟶ Y` on the essential fiber over `j : D.obj T`. -/
def essentialFiberMap {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) {X Y : B} (f : X ⟶ Y) :
    EssentialFiber D hT j X → EssentialFiber D hT j Y :=
  Quot.lift
    (fun p ↦ Quot.mk (EssentialFiberRel D hT j Y)
      ⟨(D.map f).toFunctor.obj p.1,
        eqToIso (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p.1)
          ((D.map_comp f (hT.from Y)).symm.trans
            (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))) ≪≫ p.2⟩)
    (fun p₁ p₂ h ↦
      EssentialFiberRel.casesOn h fun τ comm ↦
        Quot.sound (EssentialFiberRel.mk ((D.map f).toFunctor.mapIso τ)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ p₂.2.hom)
              (@Eq.rec (D.obj X ⟶ D.obj T) (D.map f ≫ D.map (hT.from Y))
                (fun ψ (hψ : D.map f ≫ D.map (hT.from Y) = ψ) ↦
                  (D.map (hT.from Y)).toFunctor.map ((D.map f).toFunctor.map τ.hom) ≫
                    eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p₂.1) hψ) =
                  eqToHom (congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p₁.1) hψ) ≫
                    ψ.toFunctor.map τ.hom)
                ((Category.comp_id _).trans (Category.id_comp _).symm) (D.map (hT.from X))
                ((D.map_comp f (hT.from Y)).symm.trans
                  (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X)))))).trans
              ((Category.assoc _ _ _).trans (congrArg _ comm))))))

/-- The covariant essential-fiber functor `B ⥤ Type u` of `D : B ⥤ Cat.{u, u}` over an object
`j : D.obj T` above a terminal object `T` of `B`. -/
def essentialFiberFunctor {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) (j : D.obj T) : B ⥤ Type u where
  obj X := EssentialFiber D hT j X
  map f := TypeCat.ofHom (essentialFiberMap D hT j f)
  map_id X := ConcreteCategory.hom_ext _ _ fun q ↦
    Quot.inductionOn (motive := fun r ↦
      (TypeCat.ofHom (essentialFiberMap D hT j (𝟙 X))) r =
        (𝟙 (EssentialFiber D hT j X)) r) q fun p ↦
      Quot.sound (EssentialFiberRel.mk
        (eqToIso (congrArg (fun φ : D.obj X ⟶ D.obj X ↦ φ.toFunctor.obj p.1) (D.map_id X)))
        (congrArg (· ≫ p.2.hom) (eqToHom_map (D.map (hT.from X)).toFunctor
          (congrArg (fun φ : D.obj X ⟶ D.obj X ↦ φ.toFunctor.obj p.1) (D.map_id X)))))
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun q ↦
    Quot.inductionOn (motive := fun r ↦
      (TypeCat.ofHom (essentialFiberMap D hT j (f ≫ g))) r =
        (TypeCat.ofHom (essentialFiberMap D hT j f) ≫
          TypeCat.ofHom (essentialFiberMap D hT j g)) r) q fun p ↦
    let hf : (D.map (hT.from Y)).toFunctor.obj ((D.map f).toFunctor.obj p.1) =
        (D.map (hT.from X)).toFunctor.obj p.1 :=
      congrArg (fun φ : D.obj X ⟶ D.obj T ↦ φ.toFunctor.obj p.1)
        ((D.map_comp f (hT.from Y)).symm.trans
          (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))
    let hg : (D.map (hT.from Z)).toFunctor.obj
        ((D.map g).toFunctor.obj ((D.map f).toFunctor.obj p.1)) =
        (D.map (hT.from Y)).toFunctor.obj ((D.map f).toFunctor.obj p.1) :=
      congrArg (fun φ : D.obj Y ⟶ D.obj T ↦ φ.toFunctor.obj ((D.map f).toFunctor.obj p.1))
        ((D.map_comp g (hT.from Z)).symm.trans
          (congrArg D.map (hT.hom_ext (g ≫ hT.from Z) (hT.from Y))))
    let hfg := congrArg (fun φ : D.obj X ⟶ D.obj Z ↦ φ.toFunctor.obj p.1) (D.map_comp f g)
    Quot.sound (EssentialFiberRel.mk (eqToIso hfg)
      ((congrArg (· ≫ (eqToHom hg ≫ eqToHom hf ≫ p.2.hom))
        (eqToHom_map (D.map (hT.from Z)).toFunctor hfg)).trans
        ((eqToHom_trans_assoc _ hg (eqToHom hf ≫ p.2.hom)).trans
          (eqToHom_trans_assoc _ hf p.2.hom))))

private abbrev cn := @EssentialFiberRel
private abbrev co := @EssentialFiber
private abbrev cp := @essentialFiberFunctor

/-- A diagram `D : B ⥤ Cat.{u, u}` satisfies the pseudoslice parametric-right-adjoint Street
discrete fibration condition. -/
def IsPraStreetFibration {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (T : B) (hT : IsTerminal T),
    (∀ X : B, IsStreetDiscreteFibration (D.map (hT.from X)).toFunctor) ∧
      ∀ j : D.obj T, (essentialFiberFunctor D hT j).IsCorepresentable

/-- A diagram `D : B ⥤ Cat.{u, u}` possesses a `u`-small generating family of `D`-generic
elements `(X i, d i)` whose pushforwards represent every object of every fiber `D.obj Y` up to
isomorphism. -/
def HasSmallGenericGenerator {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (ι : Type u) (X : ι → B) (d : ∀ i : ι, D.obj (X i)),
    (∀ i : ι, IsGenericElement D (X i) (d i)) ∧
      ∀ (Y : B) (e : D.obj Y),
        ∃ (i : ι) (f : X i ⟶ Y), Nonempty ((D.map f).toFunctor.obj (d i) ≅ e)

/-- A functor `q : A ⥤ B` is a strict discrete fibration. -/
def IsStrictDiscreteFibration {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (q : A ⥤ B) : Prop :=
  ∀ (a₂ : A) ⦃j₁ : B⦄ (m : j₁ ⟶ q.obj a₂),
    (∃ (a₁ : A) (h : q.obj a₁ = j₁) (α : a₁ ⟶ a₂), q.map α = eqToHom h ≫ m) ∧
      ∀ (a₁ a₁' : A) (h : q.obj a₁ = j₁) (h' : q.obj a₁' = j₁)
        (α : a₁ ⟶ a₂) (α' : a₁' ⟶ a₂),
        q.map α = eqToHom h ≫ m → q.map α' = eqToHom h' ≫ m →
          ∃ h₀ : a₁ = a₁', eqToHom h₀ ≫ α' = α

private abbrev cq := @IsPraStreetFibration
private abbrev cr := @HasSmallGenericGenerator
private abbrev cs := @IsStrictDiscreteFibration

/-- The strict terminal-slice functor `B ⥤ Over (Cat.of (D.obj T))` sending `X` to `D.map
(hT.from X) : D.obj X ⟶ D.obj T`. -/
def terminalSliceFunctor {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
    {T : B} (hT : IsTerminal T) : B ⥤ Over (Cat.of (D.obj T)) where
  obj X := Over.mk (D.map (hT.from X))
  map {X Y} f := Over.homMk (D.map f)
    ((D.map_comp f (hT.from Y)).symm.trans
      (congrArg D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))
  map_id X := Over.OverMorphism.ext (D.map_id X)
  map_comp f g := Over.OverMorphism.ext (D.map_comp f g)

private abbrev ct := @terminalSliceFunctor

/-- A diagram `D : B ⥤ Cat.{u, u}` is strictly displayed-familial. -/
def IsStrictlyDisplayedFamilial {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u}) : Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ B), Nonempty (displayedFamilial π ≅ D)

/-- The canonical discrete-category embedding `Type u ⥤ Cat.{u, u}` sending `S` to `Cat.of
(Discrete S)`. -/
def discreteCatFunctor : Type u ⥤ Cat.{u, u} where
  obj S := Cat.of (Discrete S)
  map f := (Discrete.functor fun s ↦ Discrete.mk (f s)).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl)
    (fun ⟨_⟩ ⟨_⟩ _ ↦ (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl)
    (fun ⟨_⟩ ⟨_⟩ _ ↦ (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _))

/-- The set-valued familial functor `B ⥤ Type u`. -/
def familialFunctor {B : Type u₁} [Category.{u} B] {I : Type u} (A : I → B) : B ⥤ Type u where
  obj X := (i : I) × (A i ⟶ X)
  map f := TypeCat.ofHom fun p ↦ ⟨p.1, p.2 ≫ f⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun p ↦
    congrArg (Sigma.mk (β := fun i ↦ A i ⟶ X) p.1) (Category.comp_id p.2)
  map_comp {_ _ _} f g := ConcreteCategory.hom_ext _ _ fun p ↦
    congrArg (Sigma.mk p.1) (Category.assoc p.2 f g).symm

/-- A covariant functor `G : B ⥤ Type u` is familially representable (a small coproduct of
corepresentable functors). -/
def IsFamiliallyRepresentable {B : Type u₁} [Category.{u} B] (G : B ⥤ Type u) : Prop :=
  ∃ (I : Type u) (A : I → B), Nonempty (familialFunctor A ≅ G)

private abbrev cu := @IsStrictlyDisplayedFamilial
private abbrev cv := @discreteCatFunctor
private abbrev cw := @familialFunctor
private abbrev cA := @IsFamiliallyRepresentable
private lemma ej {A : Type u₁} [Category.{v₁} A] {x y z : A}
 (h : x = y) {f : y ⟶ z} {g : x ⟶ z} (e : eqToHom h ≫ f = g) :
 f = eqToHom h.symm ≫ g := by cases h; simpa using e
private lemma eqToHom_cancel_left₂ {A : Type u₁} [Category.{v₁} A] {w x y z : A}
 (b : x = w) (a : x = y) {f : y ⟶ z} {g : w ⟶ z}
 (e : eqToHom b.symm ≫ eqToHom a ≫ f = g) :
 f = eqToHom (a.symm.trans b) ≫ g := by cases b; cases a; simpa using e
private lemma ek {A : Type u₁} [Category.{v₁} A] {w x y z : A}
 (b : w = x) (a : y = z) {f : w ⟶ y} {g : x ⟶ z}
 (e : f ≫ eqToHom a = eqToHom b ≫ g) :
 f = eqToHom b ≫ g ≫ eqToHom a.symm := by cases b; cases a; simpa using e
private lemma el {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}}
 (P : cl D) (X : B) (a : a4 P.arity X) :
 (P.5 (𝟙 X)).inv.app a = (P.4 X).1.map (eqToHom ab) ≫ eqToHom (bq (fun b : D.obj X ⟶ D.obj X =>
    b.toFunctor.obj ((P.4 X).1.obj a)) (zI D X).symm) :=
 (cancel_epi ((P.5 (𝟙 X)).hom.app a)).1 (((P.5 (𝟙 X)).hom_inv_id_app a).trans (by
  symm; rw [P.mapIso_id]; simp))
private lemma em {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}}
 (P : cl D) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)
 (a : a4 P.arity X) :
 (P.5 (f ≫ g)).inv.app a = (P.4 Z).1.map (eqToHom CostructuredArrow.map_comp) ≫
   (P.5 g).inv.app ((a8 f).obj a) ≫
   (tF (D.map g)).map ((P.5 f).inv.app a) ≫
   eqToHom (bq (fun b : D.obj X ⟶ D.obj Z =>
    b.toFunctor.obj ((P.4 X).1.obj a)) (zC D f g).symm) :=
 (cancel_epi ((P.5 (f ≫ g)).hom.app a)).1 (((P.5 (f ≫ g)).hom_inv_id_app a).trans (by
  symm; rw [P.mapIso_comp]
  simp only [aw]
  rw [← aw ((P.4 Z).1.map _), ← (P.4 Z).1.map_comp, bl, bm, (P.4 Z).1.map_id, au,
   ← aw ((P.5 g).hom.app _), bS, au,
   ← aw ((tF (D.map g)).map _), ← (tF (D.map g)).map_comp,
   bS]
  exact ((bq (eqToHom _ ≫ ·) (bq (· ≫ eqToHom _) ((tF (D.map g)).map_id _))).trans
   ((bq (eqToHom _ ≫ ·) (au _)).trans ((bl _ _).trans (bm _ _))))))
private noncomputable def en {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}} (P : cl D) :
 cc D ⥤ cc (cg P.arity) where
 obj R := ⟨R.1, (P.4 R.1).1.op ⋙ R.2⟩
 map {R1 R2} φ :=
  { base := φ.1
    fiber :=
     { app := fun a => am fun x =>
        R2.2.map ((P.5 φ.1).inv.app a.unop).op (φ.2.app (op ((P.4 R1.1).1.obj a.unop)) x)
       naturality := fun {a₁ a₂} m => cN.{u} (fun x => by
        have c : φ.2.app (op ((P.4 R1.1).1.obj a₂.unop)) (R1.2.map ((P.4 R1.1).1.map m.unop).op x) =
         R2.2.map (tM (D.map φ.1) ((P.4 R1.1).1.map m.unop)).op
          (φ.2.app (op ((P.4 R1.1).1.obj a₁.unop)) x) :=
         ac (φ.2.naturality ((P.4 R1.1).1.map m.unop).op) x
        have b : (P.4 R2.1).1.map ((a8 φ.1).map m.unop) ≫ (P.5 φ.1).inv.app a₁.unop =
         (P.5 φ.1).inv.app a₂.unop ≫
          tM (D.map φ.1) ((P.4 R1.1).1.map m.unop) :=
         (P.5 φ.1).inv.naturality m.unop
        exact (bq (R2.2.map ((P.5 φ.1).inv.app a₂.unop).op) c).trans (((cO R2.2 _ _ _).symm.trans
          (bq (fun u => R2.2.map u.op _) b.symm)).trans
          (cO R2.2 _ _ _))) } }
 map_id R := dl rfl fun a x => by
  refine (cQ ((P.4 R.1).1.op ⋙ R.2) ((a8 (𝟙 R.1)).obj a) _).trans ?_
  have g := (bq (R.2.map ((P.5 (𝟙 R.1)).inv.app a).op) (dn R ((P.4 R.1).1.obj a) x)).trans
   (cO R.2 _ _ x).symm
  refine g.trans ?_; refine (bq (fun k => R.2.map (k ≫ _).op x) (el (X := R.1) P a)).trans ?_
  rw [aw, bl, bm, av]
  exact (dn { base := R.1, fiber := (P.4 R.1).1.op ⋙ R.2 } a x).symm
 map_comp {R1 R2 R3} φ ψ := dl rfl fun a x => by
  refine (cQ ((P.4 R3.1).1.op ⋙ R3.2) ((a8 (φ.1 ≫ ψ.1)).obj a) _).trans ?_
  have e := (bq (R3.2.map ((P.5 (φ.1 ≫ ψ.1)).inv.app a).op) (dp φ ψ ((P.4 R1.1).1.obj a) x)).trans
   (cO R3.2 _ _ _).symm
  have d : ψ.2.app _ (R2.2.map ((P.5 φ.1).inv.app a).op (φ.2.app (op ((P.4 R1.1).1.obj a)) x)) =
   R3.2.map (tM (D.map ψ.1) ((P.5 φ.1).inv.app a)).op
    (ψ.2.app _ (φ.2.app (op ((P.4 R1.1).1.obj a)) x)) :=
   ac (ψ.2.naturality ((P.5 φ.1).inv.app a).op) _
  refine e.trans ((bq (fun k => R3.2.map (k ≫ _).op _) (em P φ.1 ψ.1 a)).trans ?_)
  simp only [aw, bl, bm, av]; refine (cO R3.2 _ _ _).trans ((bq _ (cO R3.2 _ _ _)).trans ?_)
  refine (bq (R3.2.map ((P.4 R3.1).1.map (eqToHom CostructuredArrow.map_comp)).op)
   (bq (R3.2.map ((P.5 ψ.1).inv.app ((a8 φ.1).obj a)).op) d.symm)).trans ?_
  symm; exact dp _ _ a x
private theorem eo {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}} (P : cl D) :
 ∃ Φ : cc (cg P.arity) ≌ cc D, cd (ca (cg P.arity)) (ca D) Φ := by
 let G := en P
 have _ : G.Faithful :=
  { map_injective := fun {R1 R2} {c e} h => by
     have hb : c.1 = e.1 := bq (fun k => k.1) h; refine dl hb fun d x => ?_
     let a := (P.4 R1.1).2.obj d; let i : (P.4 R1.1).1.obj a ≅ d := (P.4 R1.1).4.app d
     rcases c with ⟨b₁, K⟩; rcases e with ⟨b₂, J⟩; dsimp at hb; subst hb; let c : R1 ⟶ R2 := ⟨b₁, K⟩
     let e : R1 ⟶ R2 := ⟨b₁, J⟩; have A := dm h a (R1.2.map i.hom.op x)
     have H : R2.2.map ((P.5 c.1).inv.app a).op
      (c.2.app (op ((P.4 R1.1).1.obj a)) (R1.2.map i.hom.op x)) =
      R2.2.map ((P.5 c.1).inv.app a).op (e.2.app (op ((P.4 R1.1).1.obj a)) (R1.2.map i.hom.op x)) :=
      (cQ ((P.4 R2.1).1.op ⋙ R2.2) ((a8 c.1).obj a) _).symm.trans A
     have F : c.2.app (op ((P.4 R1.1).1.obj a)) (R1.2.map i.hom.op x) =
      e.2.app (op ((P.4 R1.1).1.obj a)) (R1.2.map i.hom.op x) := by
      have h2' := bq (R2.2.map ((P.5 c.1).hom.app a).op) H; simp only [← cO, bS, cQ] at h2'
      exact h2'
     have o : ∀ j : R1 ⟶ R2, j.1 = c.1 → R2.2.map (tM (D.map j.1) i.inv).op
       (j.2.app (op ((P.4 R1.1).1.obj a)) (R1.2.map i.hom.op x)) =
       j.2.app (op d) x := fun j _ => by
      have t := ac (j.2.naturality i.hom.op) x
      exact (bq (R2.2.map (tM (D.map j.1) i.inv).op) t).trans
       ((cO R2.2 _ _ _).symm.trans ((bq (fun k => R2.2.map k.op _)
        (((tF (D.map j.1)).map_comp _ _).symm.trans
         ((bq _ i.inv_hom_id).trans ((tF (D.map j.1)).map_id d)))).trans
        (cQ R2.2 _ _)))
     exact (cQ R2.2 _ _).trans ((o c rfl).symm.trans ((bq _ F).trans (o e rfl))) }
 have _ : G.Full :=
  { map_surjective := fun {R1 R2} ψ => by
     let b := P.4 R1.1
     let w : R1.2 ⟶ (tF (D.map ψ.1)).op ⋙ R2.2 :=
      { app := fun d => am fun x =>
         let a := b.2.obj d.unop; let i : b.1.obj a ≅ d.unop := b.4.app d.unop
         R2.2.map (tM (D.map ψ.1) i.inv).op (R2.2.map ((P.5 ψ.1).hom.app a).op
           (ψ.2.app (op a) (R1.2.map i.hom.op x)))
        naturality := fun {d1 d2} m => cN.{u} (fun x => by
         let a₁ := b.2.obj d1.unop; let a₂ := b.2.obj d2.unop; let g := b.4.app d1.unop
         let l := b.4.app d2.unop
         have hψ : ψ.2.app (op a₂) (R1.2.map (b.1.map (b.2.map m.unop)).op (R1.2.map g.hom.op x)) =
          R2.2.map ((P.4 R2.1).1.map ((a8 ψ.1).map (b.2.map m.unop))).op
           (ψ.2.app (op a₁) (R1.2.map g.hom.op x)) :=
          ac (ψ.2.naturality (b.2.map m.unop).op) (R1.2.map g.hom.op x)
         have y : R1.2.map (b.1.map (b.2.map m.unop)).op
          (R1.2.map g.hom.op x) = R1.2.map l.hom.op (R1.2.map m x) :=
          (cO R1.2 _ _ x).symm.trans ((bq (fun k => R1.2.map k.op x)
           (b.4.hom.naturality m.unop)).trans (cO R1.2 _ _ x))
         rw [y] at hψ
         refine (bq (fun z => R2.2.map (tM (D.map ψ.1) l.inv).op
          (R2.2.map ((P.5 ψ.1).hom.app a₂).op z)) hψ).trans ?_
         refine ((bq _ (cO R2.2 _ _ _).symm).trans (cO R2.2 _ _ _).symm).trans (Eq.trans ?_
           ((cO R2.2 _ _ _).trans (bq _ (cO R2.2 _ _ _))))
         refine bq (fun k : tO (D.map ψ.1) d2.unop ⟶ (P.4 R2.1).1.obj ((a8 ψ.1).obj a₁) =>
           R2.2.map k.op (ψ.2.app (op a₁) (R1.2.map g.hom.op x))) ?_
         have r : tM (D.map ψ.1) (b.1.map (b.2.map m.unop)) ≫ (P.5 ψ.1).hom.app a₁ =
          (P.5 ψ.1).hom.app a₂ ≫ (P.4 R2.1).1.map ((a8 ψ.1).map (b.2.map m.unop)) :=
          (P.5 ψ.1).hom.naturality (b.2.map m.unop)
         have s : m.unop ≫ g.inv = l.inv ≫ b.1.map (b.2.map m.unop) := b.4.inv.naturality m.unop
         refine (bq (tM (D.map ψ.1) l.inv ≫ ·) r.symm).trans ((aw _ _ _).symm.trans ?_)
         exact (bq (· ≫ (P.5 ψ.1).hom.app a₁) (((tF (D.map ψ.1)).map_comp _ _).symm.trans
           ((bq (tM (D.map ψ.1)) s.symm).trans
            ((tF (D.map ψ.1)).map_comp _ _)))).trans (aw _ _ _)) }
     refine ⟨⟨ψ.1, w⟩, dl rfl fun a x =>
      (cQ ((P.4 R2.1).1.op ⋙ R2.2) ((a8 ψ.1).obj a) _).trans ?_⟩
     let n : a ≅ b.2.obj (b.1.obj a) := b.3.app a
     have t : ψ.2.app (op a) x = R2.2.map ((P.4 R2.1).1.map ((a8 ψ.1).map n.hom)).op
      (ψ.2.app (op (b.2.obj (b.1.obj a))) (R1.2.map (b.4.app (b.1.obj a)).hom.op x)) := by
      have o := ac (ψ.2.naturality n.hom.op) (R1.2.map (b.4.app (b.1.obj a)).hom.op x)
      have p : R1.2.map (b.1.map n.hom).op (R1.2.map (b.4.app (b.1.obj a)).hom.op x) = x :=
       (cO R1.2 _ _ x).symm.trans ((bq (fun k => R1.2.map k.op x)
        (b.functor_unitIso_comp a)).trans (cQ R1.2 _ x))
      exact (bq (ψ.2.app (op a)) p.symm).trans o
     refine Eq.trans ?_ t.symm
     change R2.2.map ((P.5 ψ.1).inv.app a).op (R2.2.map (tM (D.map ψ.1)
       (b.4.app (b.1.obj a)).inv).op
       (R2.2.map ((P.5 ψ.1).hom.app (b.2.obj (b.1.obj a))).op _)) = _
     refine ((bq _ (cO R2.2 _ _ _).symm).trans (cO R2.2 _ _ _).symm).trans ?_
     refine bq (fun k : (P.4 R2.1).1.obj ((a8 ψ.1).obj a) ⟶ (P.4 R2.1).1.obj ((a8 ψ.1).obj
       (b.2.obj (b.1.obj a))) => R2.2.map k.op (ψ.2.app (op (b.2.obj (b.1.obj a)))
         (R1.2.map (b.4.app (b.1.obj a)).hom.op x))) ?_
     have htri' : (b.4.app (b.1.obj a)).inv = b.1.map n.hom := (au _).symm.trans
       ((bq (· ≫ (b.4.app (b.1.obj a)).inv) (b.functor_unitIso_comp a).symm).trans
        ((aw _ _ _).trans ((bq (b.1.map n.hom ≫ ·) (b.4.hom_inv_id_app _)).trans (av _))))
     have q : tM (D.map ψ.1) (b.1.map n.hom) ≫ (P.5 ψ.1).hom.app (b.2.obj (b.1.obj a)) =
      (P.5 ψ.1).hom.app a ≫ (P.4 R2.1).1.map ((a8 ψ.1).map n.hom) :=
      (P.5 ψ.1).hom.naturality n.hom
     exact (bq ((P.5 ψ.1).inv.app a ≫ ·) ((bq (· ≫ _) (bq (tM (D.map ψ.1)) htri')).trans q)).trans
      ((aw _ _ _).symm.trans ((bq (· ≫ _) ((P.5 ψ.1).inv_hom_id_app a)).trans (au _))) }
 have _ : G.EssSurj :=
  { mem_essImage := fun S =>
     ⟨⟨S.1, (P.4 S.1).2.op ⋙ S.2⟩, ⟨dt (bF S.1) (al (fun a =>
        let u : (a8 (𝟙 S.1)).obj a.unop ≅ (P.4 S.1).2.obj ((P.4 S.1).1.obj a.unop) :=
         bp ab ≪≫ (P.4 S.1).3.app a.unop
        S.2.mapIso u.op)
       (fun {a₁ a₂} m => cN.{u} (fun x => by
        change S.2.map (eqToHom ab ≫ (P.4 S.1).3.hom.app a₂.unop).op (S.2.map ((P.4 S.1).2.map
          ((P.4 S.1).1.map m.unop)).op x) =
         S.2.map ((a8 (𝟙 S.1)).map m.unop).op (S.2.map (eqToHom ab ≫
           (P.4 S.1).3.hom.app a₁.unop).op x)
        refine (cO S.2 _ _ x).symm.trans (Eq.trans ?_ (cO S.2 _ _ x))
        refine bq (fun k : (a8 (𝟙 S.1)).obj a₂.unop ⟶ (P.4 S.1).2.obj ((P.4 S.1).1.obj a₁.unop) =>
          S.2.map k.op x) ?_
        have o : m.unop ≫ (P.4 S.1).3.hom.app a₁.unop = (P.4 S.1).3.hom.app a₂.unop ≫
          (P.4 S.1).2.map ((P.4 S.1).1.map m.unop) :=
         (P.4 S.1).3.hom.naturality m.unop
        refine (aw _ _ _).trans ((bq _ o.symm).trans ((aw _ _ _).symm.trans ?_))
        refine (bq (· ≫ (P.4 S.1).3.hom.app a₁.unop) ?_).trans (aw _ _ _); refine a9 _ _ ?_
        have E := du (ab : (a8 (𝟙 S.1)).obj a₂.unop = a₂.unop)
        have C := du (ab : (a8 (𝟙 S.1)).obj a₁.unop = a₁.unop)
        exact (bq (· ≫ m.unop.1) E).trans ((au _).trans ((av _).symm.trans
          (bq (m.unop.1 ≫ ·) C.symm))))))⟩⟩ }
 have _ : G.IsEquivalence := {}
 refine ⟨G.asEquivalence.symm, ⟨al (fun S => (ca (cg P.arity)).mapIso (G.asEquivalence.4.app S))
  (fun {_ _} ψ =>
   bq cb (G.asEquivalence.4.hom.naturality ψ))⟩⟩
private lemma ep {B : Type u₁} [Category.{u} B]
 [aq B] {D : B ⥤ Cat.{u, u}} (hD : ∀ X : B, aq (D.obj X))
 (P : cl D) : aq P.Idx := by
 refine ⟨fun i e q => ?_⟩
 obtain ⟨W, s, p, l, n⟩ := IsIdempotentComplete.idempotents_split (P.arity.obj i)
  (P.arity.map e) (by rw [← ae, q])
 let a : a4 P.arity W := a5 p
 let m : a ⟶ a := a6 e (by change P.arity.map e ≫ p = p; rw [← n, aw, l, av])
 have t : m ≫ m = m := a9 _ _ q; have _ : aq (D.obj W) := hD W
 obtain ⟨w, r, o, h, d⟩ := IsIdempotentComplete.idempotents_split
  ((P.4 W).1.obj a) ((P.4 W).1.map m)
  (by rw [← ae, t])
 let k := (P.4 W).2.obj w; let c : k ⟶ a := (P.4 W).2.map r ≫ (P.4 W).3.inv.app a
 let b : a ⟶ k := (P.4 W).3.hom.app a ≫ (P.4 W).2.map o
 have j : c ≫ b = 𝟙 k := by simp only [c, b, aw, Iso.inv_hom_id_app_assoc]; rw [← ae, h, af]
 have g : b ≫ c = m := by
  simp only [c, b, aw]
  rw [← aw ((P.4 W).2.map o), ← ae, d, ← aw, show (P.4 W).3.hom.app a ≫ (P.4 W).2.map ((P.4
    W).1.map m) = m ≫ (P.4 W).3.hom.app a from ((P.4 W).3.hom.naturality m).symm, aw,
   bS]
  exact av m
 exact ⟨k.1, c.1, b.1, bq CommaMorphism.left j, bq CommaMorphism.left g⟩
private structure er {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 {ι : Type u} (X : ι → B) (d : ∀ i : ι, D.obj (X i)) : Type u where
 val : ι
private instance es {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 {ι : Type u} (X : ι → B) (d : ∀ i : ι, D.obj (X i)) : ar (er D X d) where
 Hom i j := (u : X i.val ⟶ X j.val) × (tO (D.map u) (d i.val) ⟶ d j.val)
 id i := ⟨𝟙 (X i.val), eqToHom (bq (fun a => a.toFunctor.obj (d i.val)) (D.map_id (X i.val)))⟩
 comp {i _ _} p q := ⟨p.1 ≫ q.1, eqToHom (bq (fun a => a.toFunctor.obj (d i.val)) (zC D p.1 q.1)) ≫
   (tF (D.map q.1)).map p.2 ≫ q.2⟩
 id_comp {i _} p := by
  have hb : 𝟙 (X i.val) ≫ p.1 = p.1 := au p.1; refine bu hb ?_; rw [bn, bk]
  exact (c9 _ _ _).2 HEq.rfl
 comp_id {i j} p := by
  have hb : p.1 ≫ 𝟙 (X j.val) = p.1 := av p.1; refine bu hb ((c9 _ _ _).2 ?_)
  rw [dr (D.map_id (X j.val)) p.2]; exact (c9 _ _ _).2 (by simp)
 assoc {i j _ _} p q r := by
  have hb : (p.1 ≫ q.1) ≫ r.1 = p.1 ≫ q.1 ≫ r.1 := aw p.1 q.1 r.1
  have c : (tF (D.map r.1)).map ((tF (D.map q.1)).map p.2) =
   eqToHom (bq (fun a => a.toFunctor.obj (tO (D.map p.1) (d i.val))) (zC D q.1 r.1).symm) ≫
    (tF (D.map (q.1 ≫ r.1))).map p.2 ≫
    eqToHom (bq (fun a => a.toFunctor.obj (d j.val)) (zC D q.1 r.1)) :=
   ej _ (dr (zC D q.1 r.1) p.2).symm
  have b : eqToHom (bq (fun a => a.toFunctor.obj (d i.val)) (D.map_comp (p.1 ≫ q.1) r.1)) ≫
   (tF (D.map r.1)).map (eqToHom (bq (fun a => a.toFunctor.obj (d i.val))
    (zC D p.1 q.1)) ≫ (tF (D.map q.1)).map p.2 ≫ q.2) ≫ r.2 =
   eqToHom (bq (fun a => a.toFunctor.obj (d i.val)) (bq D.map hb)) ≫
   eqToHom (bq (fun a => a.toFunctor.obj (d i.val)) (zC D p.1 (q.1 ≫ r.1))) ≫
   (tF (D.map (q.1 ≫ r.1))).map p.2 ≫
   eqToHom (bq (fun a => a.toFunctor.obj (d j.val)) (zC D q.1 r.1)) ≫
   (tF (D.map r.1)).map q.2 ≫ r.2 := by
   refine (bq (eqToHom _ ≫ ·) (bq (· ≫ r.2) (((tF (D.map r.1)).map_comp _ _).trans (bs (· ≫ ·)
     (bn (tF (D.map r.1)) _)
     (((tF (D.map r.1)).map_comp _ _).trans (bq (· ≫ _) c)))))).trans
    (by simp only [aw, bk])
  exact bu hb ((bw b).trans ((c9 _ _ _).2 HEq.rfl))
private lemma et {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}} (h : cr D) :
 bD (cl D) := by
 obtain ⟨ι, X, d, k, o⟩ := h
 let π : er D X d ⥤ B := { obj := fun i => X i.val, map := fun p => p.1 }
 let b : ∀ Y : B, a4 π Y ⥤ D.obj Y := fun Y =>
  { obj := fun a => tO (D.map a.hom) (d a.1.val)
    map := fun {a₁ a₂} m =>
     eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val)) ((bq D.map (aa m).symm).trans
       (zC D m.1.1 a₂.hom))) ≫
      (tF (D.map a₂.hom)).map m.1.2
    map_id := fun a => by
     dsimp
     change eqToHom _ ≫ (tF (D.map a.hom)).map
      (eqToHom (bq (fun c => c.toFunctor.obj (d a.1.val)) (D.map_id (X a.1.val)))) =
      𝟙 _
     rw [bn, bl, bm]
    map_comp := fun {a₁ a₂ a3} m₁ m₂ => by
     change eqToHom _ ≫ (tF (D.map a3.hom)).map (eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val))
       (zC D m₁.1.1 m₂.1.1)) ≫
       (tF (D.map m₂.1.1)).map m₁.1.2 ≫ m₂.1.2) = _
     simp only [ae, bn, aw]; have l := (bq D.map (aa m₂).symm).trans (zC D m₂.1.1 a3.hom)
     have w : (tF (D.map a₂.hom)).map m₁.1.2 ≫
      eqToHom (bq (fun c => c.toFunctor.obj (d a₂.1.val)) l) =
      eqToHom (bq (fun c => c.toFunctor.obj (tO (D.map m₁.1.1) (d a₁.1.val))) l) ≫
       (tF (D.map a3.hom)).map ((tF (D.map m₂.1.1)).map m₁.1.2) :=
      dr l m₁.1.2
     rw [← aw ((tF (D.map a₂.hom)).map m₁.1.2), w]
     simp only [bk, aw] }
 have n : ∀ Y : B, (b Y).IsEquivalence := fun Y => by
  have _ : (b Y).Faithful :=
   { map_injective := fun {a₁ a₂} {m₁ m₂} hm => by
      apply a9; apply (k a₁.1.val a₂.hom (d a₂.1.val)).1
      have hw : m₁.1.1 ≫ a₂.hom = m₂.1.1 ≫ a₂.hom := (aa m₁).trans (aa m₂).symm; refine bu hw ?_
      have q : eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val))
       (zC D m₁.1.1 a₂.hom)) ≫ (tF (D.map a₂.hom)).map m₁.1.2 =
       eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val)) (bq D.map hw)) ≫
        eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val)) (zC D m₂.1.1 a₂.hom)) ≫
        (tF (D.map a₂.hom)).map m₂.1.2 := by
       have := bq (eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val)) (bq D.map (aa m₁))) ≫ ·) hm
       simpa [b, ← aw, bl] using this
      dsimp [genericComparison]
      exact (heq_eqToHom_comp_iff _ _ _).1 (bw q) }
  have _ : (b Y).Full :=
   { map_surjective := fun {a₁ a₂} β => by
      obtain ⟨⟨u, r⟩, hp⟩ := (k a₁.1.val a₂.hom (d a₂.1.val)).2 ⟨a₁.hom, β⟩
      have x : u ≫ a₂.hom = a₁.hom := bq Sigma.fst hp; refine ⟨a6 (⟨u, r⟩ : a₁.1 ⟶ a₂.1) x, ?_⟩
      have l := (Sigma.ext_iff.1 hp).2; dsimp [genericComparison] at l; dsimp [b]
      have t : eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val))
       (bq D.map x.symm)) ≫ eqToHom (bq (fun c => c.toFunctor.obj
        (d a₁.1.val)) (zC D u a₂.hom)) ≫ (tF (D.map a₂.hom)).map r = β :=
       bx ((c9 _ _ _).2 l)
      change eqToHom _ ≫ (tF (D.map a₂.hom)).map r = β
      simpa [bk] using t }
  have _ : (b Y).EssSurj :=
   { mem_essImage := fun e => by
      obtain ⟨i, f, ⟨s⟩⟩ := o Y e
      exact ⟨a5 (f : π.obj ⟨i⟩ ⟶ Y), ⟨s⟩⟩ }
  exact {}
 exact ⟨
  { Idx := er D X d, arity := π, equiv := fun Y => (b Y).asEquivalence
    mapIso := fun {Y1 Y2} f => al (fun a => bp (bq (fun c => c.toFunctor.obj (d a.1.val))
      (zC D a.hom f).symm))
     (fun {a₁ a₂} m => by
      have w : (tF (D.map f)).map ((tF (D.map a₂.hom)).map m.1.2) ≫
       eqToHom (bq (fun c => c.toFunctor.obj (d a₂.1.val)) (zC D a₂.hom f).symm) =
       eqToHom (bq (fun c => c.toFunctor.obj (tO (D.map m.1.1) (d a₁.1.val)))
        (zC D a₂.hom f).symm) ≫
        (tF (D.map (a₂.hom ≫ f))).map m.1.2 :=
       dr (zC D a₂.hom f).symm m.1.2
      refine ((bq (· ≫ _) ((tF (D.map f)).map_comp _ _)).trans (aw _ _ _)).trans ?_
      have q : (tF (D.map f)).map (eqToHom (bq (fun c => c.toFunctor.obj (d a₁.1.val))
       ((bq D.map (aa m).symm).trans (zC D m.1.1 a₂.hom)))) =
       eqToHom (bq (fun c => tO (D.map f) (c.toFunctor.obj (d a₁.1.val)))
        ((bq D.map (aa m).symm).trans (zC D m.1.1 a₂.hom))) := bn (tF (D.map f)) _
      exact (bs (· ≫ ·) q w).trans ((bk _ _ _).trans (bk
        (bq (fun c => c.toFunctor.obj (d a₁.1.val)) (zC D a₁.hom f).symm)
        (bq (fun c => c.toFunctor.obj (d a₁.1.val)) ((bq D.map (aa ((a8 f).map m)).symm).trans
          (zC D m.1.1 (a₂.hom ≫ f)))) _).symm))
    mapIso_id := fun Y a => by
     have j : a = (a8 (𝟙 Y)).obj a := CostructuredArrow.map_id.symm
     exact ((bq _ (bn (b Y) j)).trans (bl _ _)).symm
    mapIso_comp := fun {Y1 Y2 Y3} f g a => by
     have j : (a8 g).obj ((a8 f).obj a) = (a8 (f ≫ g)).obj a := CostructuredArrow.map_comp.symm
     have q : (tF (D.map g)).map (eqToHom (bq
      (fun c => c.toFunctor.obj (d a.1.val)) (zC D a.hom f).symm)) =
      eqToHom (bq (fun c => tO (D.map g) (c.toFunctor.obj (d a.1.val))) (zC D a.hom f).symm) :=
      bn (tF (D.map g)) _
     have l : (b Y3).map (eqToHom j) = eqToHom (bq (b Y3).obj j) := bn (b Y3) j
     exact ((bq (eqToHom (bq (fun c => c.toFunctor.obj ((b Y1).obj a)) (zC D f g)) ≫ ·)
      ((bs (· ≫ ·) q ((bq (eqToHom (bq (fun c => c.toFunctor.obj
       (d a.1.val)) (D.map_comp (a.hom ≫ f) g).symm) ≫ ·) l).trans
       (bl _ _))).trans (bl _ _))).trans
      (bl _ _)).symm }⟩
private theorem eu {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
 (D : B ⥤ Cat.{u, u}) (hE : IsPresheafCategory.{u} (cc D)) :
 IsPresheafCategory.{u} B ∧ cr (D ⋙ ch) := by
 let D' := D ⋙ ch; obtain ⟨m8, _⟩ := presheafGrothendieck_karoubi_fibredEquivalence D
 have hE' : IsPresheafCategory.{u} (cc D') := by
  obtain ⟨K, _, ⟨U⟩⟩ := hE; exact ⟨K, bj, ⟨m8.symm.trans U⟩⟩
 have l2 : ∀ X : B, aq (D'.obj X) := fun X => by
  change aq (Karoubi (D.obj X))
  infer_instance
 obtain ⟨o1, I, T, L, c3⟩ := isPresheafCategory_tiny_small_skeleton hE'
 have d0 : IsSmallTinyGenerator.{u} T := by
  obtain ⟨K, _, ⟨U⟩⟩ := hE'; refine ⟨L, fun {P Q} l hφ => ?_⟩
  suffices n0 : IsIso (U.1.map l) by
   have _ := n0; exact isIso_of_fully_faithful U.1 l
  have hnat : ∀ k : K, bE fun g : yoneda.obj k ⟶ U.1.obj P =>
   g ≫ U.1.map l := fun k => by
   obtain ⟨i, ⟨J⟩⟩ := c3 (U.2.obj (yoneda.obj k)) (cU U.symm (cV k)); have e4 := hφ i
   let iL : ∀ R, (U.2.obj (yoneda.obj k) ⟶ R) ≃ (T i ⟶ R) := fun R =>
    ⟨fun f => J.inv ≫ f, fun f => J.hom ≫ f, fun f => by simp, fun f => by simp⟩
   let eP : (yoneda.obj k ⟶ U.1.obj P) ≃ (T i ⟶ P) :=
    (U.symm.toAdjunction.homEquiv (yoneda.obj k) P).symm.trans (iL P)
   let eQ : (yoneda.obj k ⟶ U.1.obj Q) ≃ (T i ⟶ Q) :=
    (U.symm.toAdjunction.homEquiv (yoneda.obj k) Q).symm.trans (iL Q)
   have b2 : ∀ g : yoneda.obj k ⟶ U.1.obj P, eQ (g ≫ U.1.map l) = eP g ≫ l := fun g => by
    dsimp [eP, eQ, iL]; rw [Adjunction.homEquiv_naturality_right_symm, aw]
   refine ⟨fun g1 g2 hg => eP.injective (e4.1
    ((b2 g1).symm.trans ((bq eQ hg).trans (b2 g2)))), fun h => ?_⟩
   obtain ⟨g0, n1⟩ := e4.2 (eQ h)
   exact ⟨eP.symm g0, eQ.injective ((b2 _).trans ((bq (· ≫ l) (eP.apply_symm_apply g0)).trans n1))⟩
  have _ : ∀ k : Kᵒᵖ, IsIso ((U.1.map l).app k) := fun k => by
   rw [bW]; have m6 := hnat k.unop
   refine ⟨fun x1 x2 hx => ?_, fun y => ?_⟩
   · have := m6.1 (show yonedaEquiv.symm x1 ≫ U.1.map l = yonedaEquiv.symm x2 ≫ U.1.map l by
      apply yonedaEquiv.injective; have hL := yonedaEquiv_comp (yonedaEquiv.symm x1) (U.1.map l)
      have hR := yonedaEquiv_comp (yonedaEquiv.symm x2) (U.1.map l); rw [aH] at hL hR
      exact hL.trans (hx.trans hR.symm))
     exact yonedaEquiv.symm.injective this
   · obtain ⟨g, hg⟩ := m6.2 (yonedaEquiv.symm y); refine ⟨yonedaEquiv g, ?_⟩
     have := bq yonedaEquiv hg; simpa [yonedaEquiv] using this
  exact NatIso.isIso_of_isIso_app (U.1.map l)
 have hB : IsPresheafCategory.{u} B := by
  let I0 : Type u := { i : I // ∀ d : D'.obj (T i).1, IsEmpty ((T i).2.obj (op d)) }
  have c0 : ∀ j : I0, IsTiny.{u} (T j.1).1 := fun j => by
   rcases (presheafGrothendieck_isTiny_classification D').2.2 (T j.1) (L j.1) with
    ⟨_, n6⟩ | ⟨d₀, ⟨r⟩⟩
   · exact n6
   · exact bC ((j.2 (tO (D'.map r.r.1) d₀)).false (r.r.2.app (op d₀) (𝟙 d₀)))
  refine (isPresheafCategory_iff_cocomplete_and_tinyGenerator B).2
   ⟨bj, ⟨I0, fun j => (T j.1).1, c0, fun {X Y} f hf => ?_⟩⟩
  have m3 : IsIso ((dP D').map f) := by
   refine d0.2 _ fun i => ?_
   by_cases H : ∀ d : D'.obj (T i).1, IsEmpty ((T i).2.obj (op d))
   · have e4 := hf ⟨i, H⟩
     let l4 : ∀ Z : B, (T i ⟶ ci D' Z) ≃ ((T i).1 ⟶ Z) := fun Z =>
      { toFun := fun l => l.1
        invFun := fun g =>
         { base := g
           fiber :=
            { app := fun d => am fun x => bC ((H d.unop).false x)
              naturality := fun {d1 _} _ =>
               cN.{u} (fun x => bC ((H d1.unop).false x)) } }
        left_inv := fun l => dl rfl fun d x => bC ((H d).false x), right_inv := fun _ => rfl }
     exact ⟨fun o3 o2 h => (l4 X).injective (e4.1 (bq cb h)), fun ψ => let ⟨g, hg⟩ := e4.2 ψ.1
       ⟨(l4 X).symm g, (l4 Y).injective hg⟩⟩
   · have j8 : ∃ d, bD ((T i).2.obj (op d)) := by
      by_contra hall; exact H fun d => ⟨fun x => hall ⟨d, ⟨x⟩⟩⟩
     obtain ⟨d, ⟨x⟩⟩ := j8; exact ⟨fun l _ => bA (l.2.app (op d) x), fun ψ => bA (ψ.2.app (op d) x)⟩
  have _ := m3; exact (bj : IsIso ((ca D').map ((dP D').map f)))
 refine ⟨hB, ?_⟩; let I1 : Type u := { i : I // ∃ d : D'.obj (T i).1, bD ((T i).2.obj (op d)) }
 have m0 : ∀ j : I1, ∃ d : D'.obj (T j.1).1, ck D' (T j.1).1 d ∧
   bD (T j.1 ≅ cj D' (T j.1).1 d) := fun j => by
  rcases (presheafGrothendieck_isTiny_classification D').2.2 (T j.1) (L j.1) with
   ⟨⟨e0⟩, _⟩ | ⟨d₀, ⟨r⟩⟩
  · obtain ⟨d, ⟨x⟩⟩ := j.2; exact bA (e0.hom.2.app (op d) x)
  · let X₀ := (T j.1).1; have hfg : r.i.1 ≫ r.r.1 = 𝟙 X₀ := bq cb r.retract
    let d1 : D'.obj X₀ := tO (D'.map r.r.1) d₀
    let pF : yoneda.obj d1 ⟶ (T j.1).2 := yonedaEquiv.symm (r.r.2.app (op d₀) (𝟙 d₀))
    let C : ∀ z : D'.obj X₀, z ⟶ (tF (D'.map r.r.1)).obj (tO (D'.map r.i.1) z) := fun z =>
     eqToHom (bq (fun ρ => ρ.toFunctor.obj z) ((zI D' X₀).symm.trans ((bq D'.map hfg.symm).trans
       (zC D' r.i.1 r.r.1))))
    let iF : (T j.1).2 ⟶ yoneda.obj d1 :=
     { app := fun z => am fun x =>
        C z.unop ≫ (tF (D'.map r.r.1)).map (r.i.2.app z x)
       naturality := fun {z1 z2} m => cN.{u} (fun x => by
        have hn : r.i.2.app z2 ((T j.1).2.map m x) =
         (tF (D'.map r.i.1)).map m.unop ≫ r.i.2.app z1 x :=
         ac (r.i.2.naturality m) x
        have hc : m.unop ≫ C z1.unop = C z2.unop ≫
         (tF (D'.map r.r.1)).map ((tF (D'.map r.i.1)).map m.unop) :=
         dr ((zI D' X₀).symm.trans ((bq D'.map hfg.symm).trans (zC D' r.i.1 r.r.1))) m.unop
        change C z2.unop ≫ (tF (D'.map r.r.1)).map (r.i.2.app z2 ((T j.1).2.map m x)) =
         m.unop ≫ C z1.unop ≫ (tF (D'.map r.r.1)).map (r.i.2.app z1 x)
        have hn' : r.i.2.app z2 ((T j.1).2.map m x) =
         (tF (D'.map r.i.1)).map m.unop ≫ r.i.2.app z1 x := hn
        rw [hn']
        refine ((bq (C z2.unop ≫ ·) ((tF (D'.map r.r.1)).map_comp _ _)).trans
         (aw _ _ _).symm).trans ?_
        rw [← hc]; exact aw _ _ _) }
    have k4 : iF ≫ pF = 𝟙 (T j.1).2 := aj (funext fun z => cN.{u} (fun x => by
      have hn : r.r.2.app (op (tO (D'.map r.i.1) z.unop)) (r.i.2.app z x) =
       (T j.1).2.map ((tF (D'.map r.r.1)).map (r.i.2.app z x)).op (r.r.2.app (op d₀) (𝟙 d₀)) := by
       have h0 : r.r.2.app (op (tO (D'.map r.i.1) z.unop)) (r.i.2.app z x ≫ 𝟙 d₀) =
        (T j.1).2.map ((tF (D'.map r.r.1)).map (r.i.2.app z x)).op (r.r.2.app (op d₀) (𝟙 d₀)) :=
        ac (r.r.2.naturality (r.i.2.app z x).op) (𝟙 d₀)
       exact (bq (r.r.2.app (op (tO (D'.map r.i.1) z.unop))) (av (r.i.2.app z x)).symm).trans h0
      have h1 := dm r.retract z.unop x; rw [dp, dn] at h1
      have h2 : (T j.1).2.map (C z.unop).op (r.r.2.app (op (tO (D'.map r.i.1) z.unop))
        (r.i.2.app z x)) =
       (T j.1).2.map (𝟙 z.unop).op x := by
       let y := r.r.2.app (op (tO (D'.map r.i.1) z.unop))
        (r.i.2.app z x)
       let e0 : z.unop ⟶ (tF (D'.map (𝟙 X₀))).obj z.unop :=
        eqToHom (bq (fun l => l.toFunctor.obj z.unop) (zI D' X₀).symm)
       have he : C z.unop = e0 ≫ eqToHom (bq (fun b => tO (D'.map b) z.unop) hfg.symm) ≫
        eqToHom (bq (fun l => l.toFunctor.obj z.unop) (zC D' r.i.1 r.r.1)) := by
        dsimp only [C]; rw [bl, bl]
       rw [he, cO, cO]
       exact (bq ((T j.1).2.map e0.op) h1).trans ((cO (T j.1).2 e0 _ x).symm.trans
         (bq (fun k => (T j.1).2.map k.op x) ((bl _ _).trans (bm _ _))))
      change (T j.1).2.map (C z.unop ≫ (tF (D'.map r.r.1)).map (r.i.2.app z x)).op
       (r.r.2.app (op d₀) (𝟙 d₀)) = x
      rw [cO, ← hn, h2, cQ]))
    obtain ⟨e, he⟩ := yoneda.map_surjective (pF ≫ iF)
    have k9 : e ≫ e = e := yoneda.map_injective (by
     rw [ae, he, aw, ← aw iF, k4, au])
    have _ := l2 X₀; obtain ⟨d, iD, pD, m5, k2⟩ := IsIdempotentComplete.idempotents_split d1 e k9
    have l0 : (T j.1).2 ≅ yoneda.obj d :=
     { hom := iF ≫ yoneda.map pD, inv := yoneda.map iD ≫ pF
       hom_inv_id := by rw [aw, ← aw (yoneda.map pD), ← ae, k2, he, aw, ← aw iF, k4, au]
       inv_hom_id := by
        rw [aw, ← aw pF, ← he, ← k2, ae, aw, ← aw (yoneda.map iD), ← ae, m5, af, au] }
    let c1 : T j.1 ≅ cj D' X₀ d := dt (bF X₀) (l0 ≪≫ bp (by
      change yoneda.obj d = (tF (D'.map (𝟙 X₀))).op ⋙ yoneda.obj d
      rw [D'.map_id]; rfl))
    exact ⟨d, ((presheafGrothendieck_isTiny_classification D').2.1 X₀ d).1
     (cT ⟨c1.inv, c1.hom, c1.inv_hom_id⟩ (L j.1)), ⟨c1⟩⟩
 choose a a0 j1 using m0; refine ⟨I1, fun j => (T j.1).1, a, a0, fun Y e => ?_⟩
 let P : cc D' := cj D' Y e
 have k7 : ∃ (j : I1) (l : cj D' (T j.1).1 (a j) ⟶ P) (s : e ⟶ (tF (D'.map l.1)).obj (a j)),
  s ≫ (dZ D' (T j.1).1 (a j) P l).2 = 𝟙 e := by
  let S : cc D' := ⟨Y,
    { obj := fun d =>
       { α : d.unop ⟶ e // ∃ (j : I1) (l : cj D' (T j.1).1 (a j) ⟶ P)
         (u : d.unop ⟶ (tF (D'.map l.1)).obj (a j)),
         u ≫ (dZ D' (T j.1).1 (a j) P l).2 = α }
      map := fun m => am fun z =>
       ⟨m.unop ≫ z.1, let ⟨j, l, u, hu⟩ := z.2; ⟨j, l, m.unop ≫ u, (aw _ _
        _).trans (bq (m.unop ≫ ·) hu)⟩⟩
      map_id := fun _ => cN.{u} (fun y => bt (au y.1))
      map_comp := fun {_ _ _} _ _ =>
       cN.{u} (fun y => bt (aw _ _ _)) }⟩
  let a1 : S ⟶ P :=
   { base := 𝟙 Y
     fiber :=
      { app := fun d => am fun y =>
         eqToHom (bq (fun l => l.toFunctor.obj d.unop) (zI D' Y)) ≫ y.1
        naturality := fun {d1 d2} m => cN.{u} (fun y => by
         have n3 : eqToHom (bq (fun l => l.toFunctor.obj d2.unop) (zI D' Y)) ≫ m.unop =
          (tF (D'.map (𝟙 Y))).map m.unop ≫
           eqToHom (bq (fun l => l.toFunctor.obj d1.unop) (zI D' Y)) :=
          (dr (zI D' Y) m.unop).symm
         change eqToHom _ ≫ m.unop ≫ y.1 = (tF (D'.map (𝟙 Y))).map m.unop ≫ eqToHom _ ≫ y.1
         rw [← aw, n3, aw]) } }
  have _ : IsIso a1 := by
   refine d0.2 _ fun i => ?_
   refine ⟨fun j3 j2 h => ?_, fun N => ?_⟩
   · have hb : j3.1 = j2.1 := (av j3.1).symm.trans ((bq cb h).trans (av j2.1))
     refine dl hb fun d x => ?_
     have h0 := dm h d x; have hL := dp j3 a1 d x; have hR := dp j2 a1 d x
     rcases j3 with ⟨b₁, f1⟩; rcases j2 with ⟨b₂, f2⟩; change b₁ = b₂ at hb; subst hb
     have h1 : eqToHom (bq (fun b => tO (D'.map b) d) (bq cb h).symm) ≫
      eqToHom (bq (fun l => l.toFunctor.obj d) (zC D' b₁ (𝟙 Y))) ≫
      eqToHom (bq (fun l => l.toFunctor.obj (tO (D'.map b₁) d)) (zI D' Y)) ≫ (f1.app (op d) x).1 =
      eqToHom (bq (fun l => l.toFunctor.obj d) (zC D' b₁ (𝟙 Y))) ≫
      eqToHom (bq (fun l => l.toFunctor.obj (tO (D'.map b₁) d)) (zI D' Y)) ≫ (f2.app (op d) x).1 :=
      (bq (P.2.map (eqToHom _).op) hL).symm.trans (h0.trans hR)
     have h2 : eqToHom (bq (fun l => l.toFunctor.obj d) (zC D' b₁ (𝟙 Y))) ≫
      eqToHom (bq (fun l => l.toFunctor.obj (tO (D'.map b₁) d)) (zI D' Y)) ≫ (f1.app (op d) x).1 =
      eqToHom (bq (fun l => l.toFunctor.obj d) (zC D' b₁ (𝟙 Y))) ≫
      eqToHom (bq (fun l => l.toFunctor.obj (tO (D'.map b₁) d)) (zI D' Y)) ≫ (f2.app (op d) x).1 :=
      (bk _ _ _).symm.trans h1
     have h3 : (f1.app (op d) x).1 = (f2.app (op d) x).1 := (cancel_epi _).1 ((cancel_epi _).1 h2)
     exact (cQ S.2 _ _).trans (bt h3)
   · by_cases j8 : ∃ d, bD ((T i).2.obj (op d))
     · let j : I1 := ⟨i, j8⟩; let J := (j1 j).some; let l : cj D' (T j.1).1 (a j) ⟶ P := J.inv ≫ N
       have l7 : ∀ (d : D'.obj (T i).1) (x : (T i).2.obj (op d)),
        ∃ u : tO (D'.map N.1) d ⟶ (tF (D'.map l.1)).obj (a j), u ≫ (dZ D' (T j.1).1 (a j) P l).2 =
          N.2.app (op d) x := fun d x => by
        have k5 : J.hom ≫ l = N := c6 J N; have hb : J.hom.1 ≫ l.1 = N.1 := bq cb k5
        have hc := dm k5 d x; rw [dp] at hc
        let v : tO (D'.map J.hom.1) d ⟶ a j := J.hom.2.app (op d) x
        have j4 : l.2.app (op (tO (D'.map J.hom.1) d)) v =
         (tF (D'.map l.1)).map v ≫ l.2.app (op (a j)) (𝟙 (a j)) := by
         have h0 := ac (l.2.naturality v.op) (𝟙 (a j)); exact (bq (l.2.app _) (av v).symm).trans h0
        refine ⟨eqToHom (bq (fun ρ => ρ.toFunctor.obj d)
         ((bq D'.map hb.symm).trans (zC D' J.hom.1 l.1))) ≫
         (tF (D'.map l.1)).map v, ?_⟩
        change (eqToHom _ ≫ (tF (D'.map l.1)).map v) ≫
         l.2.app (op (a j)) (𝟙 (a j)) = N.2.app (op d) x
        have l1 : eqToHom (bq (fun ρ => ρ.toFunctor.obj d)
         ((bq D'.map hb.symm).trans (zC D' J.hom.1 l.1))) ≫
         l.2.app (op (tO (D'.map J.hom.1) d)) v =
         N.2.app (op d) x :=
         (bk (bq (fun b => tO (D'.map b) d) hb.symm)
          (bq (fun ρ => ρ.toFunctor.obj d) (zC D' J.hom.1 l.1))
          (l.2.app (op (tO (D'.map J.hom.1) d)) v)).symm.trans hc
        exact (aw (eqToHom _) ((tF (D'.map l.1)).map v) (l.2.app (op (a j)) (𝟙 (a j)))).trans
         ((bq (eqToHom _ ≫ ·) j4.symm).trans l1)
       refine ⟨
        { base := N.1
          fiber :=
           { app := fun d => am fun x =>
              ⟨N.2.app d x, j, l, l7 d.unop x⟩
             naturality := fun {_ _} m => cN.{u} (fun x => bt
              (by exact ac (N.2.naturality m) x)) } }, ?_⟩
       refine dl (av N.1) fun d x => ?_
       refine (bq (P.2.map (eqToHom _).op) (dp _ a1 d x)).trans ?_
       exact (bk (bq (fun b => tO (D'.map b) d) (av N.1).symm)
        (bq (fun l => l.toFunctor.obj d) (zC D' N.1 (𝟙 Y))) _).trans
        ((bk _ (bq (fun l => l.toFunctor.obj (tO (D'.map N.1) d)) (zI D' Y))
         (N.2.app (op d) x)).trans
         ((bq (· ≫ _) (bm _ _)).trans (au _)))
     · have H : ∀ d, IsEmpty ((T i).2.obj (op d)) := fun d =>
        ⟨fun x => j8 ⟨d, ⟨x⟩⟩⟩
       exact ⟨
        { base := N.1
          fiber :=
           { app := fun d => am fun x => bC ((H d.unop).false x)
             naturality := fun {d1 _} _ =>
              cN.{u} (fun x => bC ((H d1.unop).false x)) } },
        dl (av N.1) fun d x => bC ((H d).false x)⟩
  let ρ : P ⟶ S := inv a1; have a2 : ρ ≫ a1 = 𝟙 P := IsIso.inv_hom_id a1
  have hb : ρ.1 = 𝟙 Y := (av ρ.1).symm.trans (bq cb a2); let y0 := ρ.2.app (op e) (𝟙 e)
  obtain ⟨j, l, u, hu⟩ := y0.2
  have n5 : eqToHom (bq (fun b => tO (D'.map b) e) (bq cb a2).symm) ≫
   eqToHom (bq (fun c => c.toFunctor.obj e) (zC D' ρ.1 (𝟙 Y))) ≫
   eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map ρ.1) e)) (zI D' Y)) ≫ y0.1 =
   eqToHom (bq (fun c => c.toFunctor.obj e) (zI D' Y)) ≫ 𝟙 e :=
   (bq (P.2.map (eqToHom _).op) (dp ρ a1 e (𝟙 e))).symm.trans ((dm a2 e (𝟙 e)).trans (dn P e (𝟙 e)))
  have m9 : eqToHom (bq (fun c => c.toFunctor.obj e)
   ((bq D'.map hb).trans (zI D' Y)).symm) ≫ y0.1 = 𝟙 e := by
   have l1 : eqToHom (bq (fun c => c.toFunctor.obj e) (zI D' Y)) ≫
    eqToHom (bq (fun c => c.toFunctor.obj e) ((bq D'.map hb).trans (zI D' Y)).symm) ≫ y0.1 =
    eqToHom (bq (fun c => c.toFunctor.obj e) (zI D' Y)) ≫ 𝟙 e :=
    (bk _ _ y0.1).trans (((bk _ _ (eqToHom _ ≫ y0.1)).trans (bk _ _ y0.1)).symm.trans n5)
   exact (cancel_epi _).1 l1
  exact ⟨j, l, eqToHom (bq (fun c => c.toFunctor.obj e) ((bq D'.map hb).trans (zI D' Y)).symm) ≫ u,
   (aw _ _ _).trans ((bq _ hu).trans m9)⟩
 obtain ⟨j, l, s, hs⟩ := k7; let f : (T j.1).1 ⟶ Y := l.1
 let G : tO (D'.map f) (a j) ⟶ e := (dZ D' (T j.1).1 (a j) P l).2; have h6 : s ≫ G = 𝟙 e := hs
 obtain ⟨⟨u, F⟩, huδ⟩ := (a0 j f (a j)).2 ⟨f, G ≫ s⟩; have p : u ≫ f = f := bq Sigma.fst huδ
 have j5 : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) ≫ (tF (D'.map f)).map F =
  eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p)) ≫ (G ≫ s) := by
  have h2 : HEq (eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) ≫
   (tF (D'.map f)).map F) (G ≫ s) := (Sigma.ext_iff.1 huδ).2
  have h3 : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p.symm)) ≫
   eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) ≫
   (tF (D'.map f)).map F = G ≫ s :=
   bx ((c9 _ _ _).2 h2)
  exact ej _ h3
 let Q := cj D' (T j.1).1 (a j); let E : Q ⟶ Q := (dZ D' (T j.1).1 (a j) Q).symm ⟨u, F⟩
 have k6 : E ≫ l = (dZ D' (T j.1).1 (a j) P).symm ⟨f, G⟩ := by
  apply (dZ D' (T j.1).1 (a j) P).injective; rw [e5, aH]
  have f0 : dZ D' (T j.1).1 (a j) Q E = ⟨u, F⟩ := aH _ _; have n9 : E.1 = u := bq Sigma.fst f0
  have k1 : E.2.app (op (a j)) (𝟙 (a j)) = F := by
   have := (Sigma.ext_iff.1 f0).2; cases n9; exact bx this
  have M : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) ≫ (tF (D'.map f)).map F ≫ G =
   eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p)) ≫ G := by
   have h1 := bq (· ≫ G) j5; refine (aw _ _ _).symm.trans (h1.trans ?_)
   exact (aw _ _ _).trans (bq _ ((aw _ _ _).trans ((bq (G ≫ ·) h6).trans (av G))))
  have n2 : l.2.app (op (tO (D'.map u) (a j))) F = (tF (D'.map f)).map F ≫ G := by
   have := ac (l.2.naturality F.op) (𝟙 (a j)); exact (bq (l.2.app _) (av F).symm).trans this
  have hEb' : E.1 ≫ f = f := p
  have hfn' : l.2.app (op (tO (D'.map E.1) (a j)))
   (E.2.app (op (a j)) (𝟙 (a j))) = (tF (D'.map f)).map F ≫ G :=
   (bq (l.2.app (op (tO (D'.map u) (a j)))) k1).trans n2
  refine bu hEb' ?_
  have j6 : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' E.1 f)) ≫
   l.2.app (op (tO (D'.map E.1) (a j))) (E.2.app (op (a j)) (𝟙 (a j))) =
   eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map hEb')) ≫ G :=
   (bq (eqToHom _ ≫ ·) hfn').trans M
  exact (bw j6).trans ((c9 _ _ _).2 HEq.rfl)
 have k0 : E ≫ E = E := by
  apply (dZ D' (T j.1).1 (a j) Q).injective; rw [e5, aH]; apply (a0 j f (a j)).1
  have h1 : (u ≫ u) ≫ f = u ≫ f := by rw [aw, p, p]
  refine bu h1 ?_
  have m4 : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (D'.map_comp (u ≫ u) f)) ≫
   (tF (D'.map f)).map (eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u u)) ≫
     (tF (D'.map u)).map F ≫ F) =
   eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map (h1.trans p))) ≫ (G ≫ s) := by
   have l8 : (tF (D'.map (u ≫ f))).map F =
    eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j)))
     (bq D'.map p)) ≫ (tF (D'.map f)).map F ≫
     eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p.symm)) := by
    have hc := dr (bq D'.map p) F
    have hc' := bq (· ≫ eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p.symm))) hc
    simpa only [aw, bl, bm, av] using hc'
   have n4 : (tF (D'.map f)).map ((tF (D'.map u)).map F) =
    eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j))) (zC D' u f).symm) ≫
     (tF (D'.map (u ≫ f))).map F ≫
     eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) :=
    ej _ (dr (zC D' u f) F).symm
   have hδ' : (tF (D'.map f)).map F = eqToHom (bq (fun c => c.toFunctor.obj (a j))
     ((zC D' u f).symm.trans (bq D'.map p))) ≫ (G ≫ s) :=
    (ej _ j5).trans (bk _ _ _)
   refine (bq (eqToHom _ ≫ ·) (((tF (D'.map f)).map_comp _ _).trans
    (bs (· ≫ ·) (bn (tF (D'.map f)) _) (((tF (D'.map f)).map_comp _ _).trans
      (bs (· ≫ ·) n4 hδ'))))).trans ?_
   have h2 : eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j))) (zC D' u f).symm) ≫
    (tF (D'.map (u ≫ f))).map F ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f)) =
    eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j)))
     ((zC D' u f).symm.trans (bq D'.map p))) ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j)) ((zC D' u f).symm.trans (bq D'.map p))) ≫
    (G ≫ s) ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j)) ((bq D'.map p.symm).trans (zC D' u f))) := by
    rw [l8, hδ']
    refine (bq (_ ≫ ·) (aw _ _ _)).trans ((bk (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j)))
       (zC D' u f).symm)
      (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j)))
       (bq D'.map p)) _).trans (bq (eqToHom _ ≫ ·) ?_))
    let e1 := eqToHom (bq (fun c => c.toFunctor.obj (a j))
     ((zC D' u f).symm.trans (bq D'.map p)))
    let e2 := eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map p.symm))
    let e3 := eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f))
    exact (aw (e1 ≫ (G ≫ s)) e2 e3).trans ((aw e1 (G ≫ s) (e2 ≫ e3)).trans
      (bq (e1 ≫ ·) (bq ((G ≫ s) ≫ ·) (bl _ _))))
   have h3 : (eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j))) (zC D' u f).symm) ≫
    (tF (D'.map (u ≫ f))).map F ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u f))) ≫
    (eqToHom (bq (fun c => c.toFunctor.obj (a j))
     ((zC D' u f).symm.trans (bq D'.map p))) ≫ (G ≫ s)) =
    eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map u) (a j)))
     ((zC D' u f).symm.trans (bq D'.map p))) ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j))
     ((zC D' u f).symm.trans (bq D'.map p))) ≫ (G ≫ s) := by
    rw [h2]
    refine (aw _ _ _).trans (bq (eqToHom _ ≫ ·) ((aw _ _ _).trans (bq (eqToHom _ ≫ ·)
      ((aw _ _ _).trans ?_))))
    have hmid : eqToHom (bq (fun c => c.toFunctor.obj (a j))
     ((bq D'.map p.symm).trans (zC D' u f))) ≫
     eqToHom (bq (fun c => c.toFunctor.obj (a j))
      ((zC D' u f).symm.trans (bq D'.map p))) ≫ (G ≫ s) = G ≫ s :=
     (bk _ _ _).trans ((bq (· ≫ _) (bm _ _)).trans (au _))
    exact (bq ((G ≫ s) ≫ ·) hmid).trans ((aw G s _).trans (bq (G ≫ ·) ((aw s G s).symm.trans
      ((bq (· ≫ s) h6).trans (au s)))))
   exact (bq (eqToHom _ ≫ ·) ((bq (_ ≫ ·) h3).trans ((bk _ _ _).trans (bk _ _ _)))).trans (bk _ _ _)
  have f0 : dZ D' (T j.1).1 (a j) Q E = ⟨u, F⟩ := aH _ _
  have k1 : E.2.app (op (a j)) (𝟙 (a j)) = F := bx (Sigma.ext_iff.1 f0).2
  have n8 : E.2.app (op (tO (D'.map u) (a j))) F = (tF (D'.map u)).map F ≫ F := by
   have h0 : E.2.app (op (tO (D'.map u) (a j))) (F ≫ 𝟙 (a j)) =
    (tF (D'.map u)).map F ≫ E.2.app (op (a j)) (𝟙 (a j)) :=
    ac (E.2.naturality F.op) (𝟙 (a j))
   rw [k1] at h0; exact (bq (E.2.app _) (av F).symm).trans h0
  have o0 : (genericComparison D' (a j) f (a j)
   ⟨u ≫ u, eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u u)) ≫
    E.2.app (op (tO (D'.map u) (a j))) (E.2.app (op (a j)) (𝟙 (a j)))⟩).2 =
   eqToHom (bq (fun c => c.toFunctor.obj (a j)) (D'.map_comp (u ≫ u) f)) ≫ (tF (D'.map f)).map
     (eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' u u)) ≫ (tF (D'.map u)).map F ≫ F) := by
   dsimp [genericComparison]; rw [k1, n8]
  refine (bw o0).trans ?_; dsimp [genericComparison]; rw [m4, j5]
  exact (c9 _ _ _).2 ((heq_eqToHom_comp_iff _ _ _).2 HEq.rfl)
 obtain ⟨R, iR, pR, k3, h9⟩ := IsIdempotentComplete.idempotents_split Q E k0
 have j9 : IsTiny.{u} R := cT ⟨iR, pR, k3⟩ (e8 D' (a0 j)); obtain ⟨i0, ⟨c2⟩⟩ := c3 R j9
 have m2 : ∃ d, bD ((T i0).2.obj (op d)) := by
  by_contra hall; have H : ∀ d, IsEmpty ((T i0).2.obj (op d)) := fun d => ⟨fun x => hall ⟨d, ⟨x⟩⟩⟩
  let ψ : Q ⟶ T i0 := pR ≫ c2.hom
  have m1 : ∃ d, bD (R.2.obj (op d)) := by
   have e4 : pR.1 ≫ iR.1 ≫ f = f := by
    have := bq cb (bq (· ≫ l) h9)
    have hEφ' : (E ≫ l).1 = f := by rw [k6]; rfl
    exact ((aw pR.1 iR.1 f).symm.trans this).trans hEφ'
   let N : Q ⟶ P := pR ≫ iR ≫ l
   have l7 : N = l := by dsimp only [N]; rw [← aw, h9, k6]; exact (aI (dZ D' (T j.1).1 (a j) P) l)
   refine ⟨tO (D'.map pR.1) (a j), ⟨pR.2.app (op (a j)) (𝟙 (a j))⟩⟩
  obtain ⟨d, ⟨x⟩⟩ := m1; exact (H (tO (D'.map c2.hom.1) d)).false (c2.hom.2.app (op d) x)
 let A : I1 := ⟨i0, m2⟩; let g3 : cj D' (T A.1).1 (a A) ≅ R := (j1 A).some.symm ≪≫ c2.symm
 obtain ⟨W, V, h5, h4⟩ : ∃ (W : cj D' (T A.1).1 (a A) ⟶ Q) (V : Q ⟶ cj D' (T A.1).1 (a A)),
   W ≫ V = 𝟙 _ ∧ V ≫ W = E :=
  ⟨g3.hom ≫ iR, pR ≫ g3.inv, by simp only [aw, ← aw iR, k3, au, Iso.hom_inv_id],
   by simp only [aw, ← aw g3.inv, bQ, au, h9]⟩
 let q := (dZ D' (T A.1).1 (a A) Q W).1
 let w : tO (D'.map q) (a A) ⟶ a j := (dZ D' (T A.1).1 (a A) Q W).2
 let r := (dZ D' (T j.1).1 (a j) _ V).1
 let t : tO (D'.map r) (a j) ⟶ a A := (dZ D' (T j.1).1 (a j) _ V).2; refine ⟨A, q ≫ f, ⟨?_⟩⟩
 have k8 : q ≫ r = 𝟙 (T A.1).1 := bq cb h5; have j7 : r ≫ q = u := bq cb h4
 have l9 : r ≫ q ≫ f = f := (aw r q f).symm.trans ((bq (· ≫ f) j7).trans p)
 let n : tO (D'.map (q ≫ f)) (a A) ⟶ (tF (D'.map f)).obj (a j) :=
  eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zC D' q f)) ≫ (tF (D'.map f)).map w
 let o : tO (D'.map f) (a j) ⟶ (tF (D'.map (q ≫ f))).obj (a A) :=
  eqToHom (bq (fun c => c.toFunctor.obj (a j)) ((bq D'.map l9.symm).trans (zC D' r (q ≫ f)))) ≫
   (tF (D'.map (q ≫ f))).map t
 have n7 : n ≫ o = 𝟙 _ := by
  have h8 : (tF (D'.map r)).map w ≫ t = eqToHom (bq (fun c => c.toFunctor.obj (a A))
    ((zC D' q r).symm.trans ((bq D'.map k8).trans (zI D' _)))) := by
   have h1 := bq (dZ D' (T A.1).1 (a A) _) h5; rw [e5] at h1
   have h1' : (dZ D' (T A.1).1 (a A) (cj D' (T A.1).1 (a A))) (𝟙 _) =
    ⟨𝟙 _, eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zI D' _))⟩ :=
    bu rfl (bw ((dn (cj D' (T A.1).1 (a A)) (a A) (𝟙 (a A))).trans (av
      (eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zI D' _))))))
   rw [h1'] at h1
   have l3 : HEq (eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zC D' q r)) ≫
    (tF (D'.map r)).map w ≫ t)
    (eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zI D' _))) := by
    have h20' := (Sigma.ext_iff.1 h1).2
    have l5 : V.2.app (op (tO (D'.map q) (a A))) w = (tF (D'.map r)).map w ≫ t := by
     have := ac (V.2.naturality w.op) (𝟙 (a j)); exact (bq (V.2.app _) (av w).symm).trans this
    exact (bw (bq (eqToHom _ ≫ ·) l5.symm)).trans h20'
   have h2' : eqToHom (bq (fun c => c.toFunctor.obj (a A)) (bq D'.map k8.symm)) ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zC D' q r)) ≫
    (tF (D'.map r)).map w ≫ t =
    eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zI D' _)) :=
    bx ((c9 _ _ _).2 l3)
   exact (eqToHom_cancel_left₂ (bq (fun c => c.toFunctor.obj (a A))
    (bq D'.map k8)) _ h2').trans (bl _ _)
  dsimp [n, o]; have h7 := (bq D'.map l9.symm).trans (zC D' r (q ≫ f))
  have hc : (tF (D'.map f)).map w ≫ eqToHom (bq (fun c => c.toFunctor.obj (a j)) h7) =
   eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map q) (a A))) h7) ≫
    (tF (D'.map (q ≫ f))).map ((tF (D'.map r)).map w) :=
   dr h7 w
  have hmid : (tF (D'.map f)).map w ≫ (eqToHom (bq (fun c => c.toFunctor.obj (a j)) h7) ≫
    (tF (D'.map (q ≫ f))).map t) =
   eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map q) (a A))) h7) ≫
    ((tF (D'.map (q ≫ f))).map ((tF (D'.map r)).map w) ≫ (tF (D'.map (q ≫ f))).map t) :=
   (aw _ _ _).symm.trans ((bq (· ≫ _) hc).trans (aw _ _ _))
  refine (aw _ _ _).trans ((bq _ hmid).trans ?_)
  have b1 : (tF (D'.map (q ≫ f))).map ((tF (D'.map r)).map w) ≫ (tF (D'.map (q ≫ f))).map t =
   (tF (D'.map (q ≫ f))).map ((tF (D'.map r)).map w ≫ t) :=
   ((tF (D'.map (q ≫ f))).map_comp _ _).symm
  refine (bq (eqToHom _ ≫ ·) (bq (eqToHom _ ≫ ·) (b1.trans ((bq (tF (D'.map (q ≫ f))).map h8).trans
    (bn (tF (D'.map (q ≫ f))) _))))).trans ?_
  exact (bq _ (bl _ _)).trans ((bl _ _).trans (bm _ _))
 have m7 : o ≫ n = G ≫ s := by
  have a3 : (tF (D'.map q)).map t ≫ w = eqToHom (bq (fun c => c.toFunctor.obj (a j))
    ((zC D' r q).symm.trans (bq D'.map j7))) ≫ F := by
   have h1 := bq (dZ D' (T j.1).1 (a j) Q) h4
   have f0 : dZ D' (T j.1).1 (a j) Q E = ⟨u, F⟩ := aH _ _; rw [e5, f0] at h1
   have l3 : HEq (eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' r q)) ≫
    (tF (D'.map q)).map t ≫ w) F := by
    have h20' := (Sigma.ext_iff.1 h1).2
    have l6 : W.2.app (op (tO (D'.map r) (a j))) t = (tF (D'.map q)).map t ≫ w := by
     have := ac (W.2.naturality t.op) (𝟙 (a A)); exact (bq (W.2.app _) (av t).symm).trans this
    exact (bw (bq (eqToHom _ ≫ ·) l6.symm)).trans h20'
   have h3' : eqToHom (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map j7.symm)) ≫
    eqToHom (bq (fun c => c.toFunctor.obj (a j)) (zC D' r q)) ≫
    (tF (D'.map q)).map t ≫ w = F :=
    bx ((c9 _ _ _).2 l3)
   exact eqToHom_cancel_left₂ (bq (fun c => c.toFunctor.obj (a j)) (bq D'.map j7)) _ h3'
  dsimp [n, o]
  have hc : (tF (D'.map (q ≫ f))).map t ≫
   eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zC D' q f)) =
   eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map r) (a j))) (zC D' q f)) ≫
    (tF (D'.map f)).map ((tF (D'.map q)).map t) :=
   dr (zC D' q f) t
  have hmid : (tF (D'.map (q ≫ f))).map t ≫
   (eqToHom (bq (fun c => c.toFunctor.obj (a A)) (zC D' q f)) ≫ (tF (D'.map f)).map w) =
   eqToHom (bq (fun c => c.toFunctor.obj (tO (D'.map r) (a j))) (zC D' q f)) ≫
    (tF (D'.map f)).map ((tF (D'.map q)).map t ≫ w) :=
   (aw _ _ _).symm.trans ((bq (· ≫ _) hc).trans
    ((aw _ _ _).trans (bq _ ((tF (D'.map f)).map_comp _ _).symm)))
  have hδ' : (tF (D'.map f)).map F = eqToHom (bq (fun c => c.toFunctor.obj (a j))
    ((zC D' u f).symm.trans (bq D'.map p))) ≫ (G ≫ s) :=
   (ej _ j5).trans (bk _ _ _)
  refine (aw _ _ _).trans ((bq _ hmid).trans ?_)
  refine (bq (eqToHom _ ≫ ·) (bq (eqToHom _ ≫ ·) ((bq (tF (D'.map f)).map a3).trans
    (((tF (D'.map f)).map_comp _ _).trans (bs (· ≫ ·) (bn (tF (D'.map f)) _) hδ'))))).trans ?_
  exact (bk _ _ _).trans ((bk _ _ _).trans ((bk _ _ _).trans ((bq (· ≫ _) (bm _ _)).trans (au _))))
 exact
  { hom := n ≫ G, inv := s ≫ o
    hom_inv_id := by
     have M : (n ≫ G) ≫ (s ≫ o) = (n ≫ o) ≫ (n ≫ o) := ((aw _ _ _).trans (bq (n ≫ ·)
       ((aw _ _ _).symm.trans (bq (· ≫ o) m7.symm)))).trans
       ((bq (n ≫ ·) (aw _ _ _)).trans (aw _ _ _).symm)
     rw [M, n7, au]
    inv_hom_id := by
     have M : (s ≫ o) ≫ (n ≫ G) = (s ≫ G) ≫ (s ≫ G) := ((aw _ _ _).trans (bq (s ≫ ·)
       ((aw _ _ _).symm.trans (bq (· ≫ G) m7)))).trans
       ((bq (s ≫ ·) (aw _ _ _)).trans (aw _ _ _).symm)
     rw [M, h6, au] }
private lemma ew {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 {T : B} (hT : IsTerminal T) (j : D.obj T) (X : B) :
 _root_.Equivalence (cn D hT j X) where
 refl p := ⟨bF p.1, by dsimp; rw [af, au]⟩
 symm := fun ⟨c, h⟩ => ⟨c.symm, by
  rw [← h, ← aw, ← ae, Iso.symm_hom, bQ, af, au]⟩
 trans := fun ⟨b, e⟩ ⟨a, d⟩ => ⟨b ≪≫ a, by
  rw [Iso.trans_hom, ae, aw, d, e]⟩
private lemma ez {B : Type u₁} [Category.{u} B] (D : B ⥤ Cat.{u, u})
 {T : B} (hT : aU T) (j : D.obj T) (X : B)
 {p₁ p₂ : (a : D.obj X) × (tO (D.map (hT.from X)) a ≅ j)}
 (h : Quot.mk (cn D hT j X) p₁ = Quot.mk (cn D hT j X) p₂) :
 cn D hT j X p₁ p₂ := by
 let s : Setoid _ := ⟨cn D hT j X, ew D hT j X⟩
 exact Quotient.exact (s := s) h
private lemma eD {B : Type u₁} [Category.{u} B]
 {I : Type u} [ar I] (π : I ⥤ B) {X Y : B} (f : X ⟶ Y) :
 cm (a8 (S := π) f) := by
 refine ⟨⟨fun {_ _} {f1 f2} h => a9 f1 f2 (bq (fun m => m.1) h)⟩, fun a₂ j₁ m => ⟨?_, ?_⟩⟩
 · refine ⟨a5 (π.map m.1 ≫ a₂.hom), a7 (bF j₁.1) (by
     dsimp; rw [af, au, aw]
     exact (aa m).symm),
    a6 m.1 rfl,
    a9 _ _ (au m.1).symm⟩
 · intro a₁ a₁' i σ' g α' j e; have d : g.1 = i.hom.1 ≫ m.1 := bq CommaMorphism.left j
   have b : α'.1 = σ'.hom.1 ≫ m.1 := bq CommaMorphism.left e
   let c : a₁.1 ≅ a₁'.1 :=
    ((CostructuredArrow.proj π Y).mapIso i) ≪≫ ((CostructuredArrow.proj π Y).mapIso σ').symm
   have a : c.hom ≫ α'.1 = g.1 := by
    change (i.hom.1 ≫ σ'.inv.1) ≫ α'.1 = g.1
    rw [b, aw, ← aw σ'.inv.1,
     show σ'.inv.1 ≫ σ'.hom.1 = 𝟙 j₁.1 from bq CommaMorphism.left σ'.inv_hom_id,
     au, d]
   refine ⟨a7 c ?_, a9 _ _ a, a9 _ _ rfl⟩; rw [← aa α', ← aw, ← π.map_comp, a, aa g]
private lemma eE {A V B B' : Type u} [ar A] [ar V] [ar B] [ar B']
 {q : A ⥤ B} {c : V ⥤ B'} (b : A ≌ V) (d : B ≌ B')
 (a : b.1 ⋙ c ≅ q ⋙ d.1) (hq : cm q) :
 cm c := by
 have _ : q.Faithful := hq.1; have _ : (b.1 ⋙ c).Faithful := Functor.Faithful.of_iso a.symm
 have r : c.Faithful := ⟨fun {o n} {f1 f2} hf => by
  let H := b.4.app o; let C := b.4.app n
  have S : c.map (b.1.map (b.2.map f1)) = c.map (b.1.map (b.2.map f2)) := by
   have F : ∀ g : o ⟶ n, b.1.map (b.2.map g) = H.hom ≫ g ≫ C.inv := fun g => by
    have Y : b.1.map (b.2.map g) ≫ C.hom = H.hom ≫ g := b.4.hom.naturality g
    rw [← aw, ← Y, aw, C.hom_inv_id]; exact (av _).symm
   rw [F f1, F f2, c.map_comp, c.map_comp, c.map_comp, c.map_comp, hf]
  have Z : b.2.map f1 = b.2.map f2 := (b.1 ⋙ c).map_injective S
  exact b.2.map_injective Z⟩
 refine ⟨r, fun s p W => ?_⟩; let a₂ : A := b.2.obj s; let i : b.1.obj a₂ ≅ s := b.4.app s
 let j₁ : B := d.2.obj p; let h : d.1.obj j₁ ≅ p := d.4.app p
 let m : j₁ ⟶ q.obj a₂ := (bX d.1).preimage (h.hom ≫ W ≫ c.map i.inv ≫ a.hom.app a₂)
 have hm : d.1.map m = h.hom ≫ W ≫ c.map i.inv ≫ a.hom.app a₂ := (bX d.1).map_preimage _
 obtain ⟨⟨a₁, σ, U, X⟩, huniq⟩ := hq.2 a₂ m
 refine ⟨⟨b.1.obj a₁, a.app a₁ ≪≫ d.1.mapIso σ ≪≫ h, b.1.map U ≫ i.hom, ?_⟩, ?_⟩
 · dsimp; have hnat := a.hom.naturality U; dsimp at hnat
   rw [c.map_comp, aw, aw, show c.map (b.1.map U) =
     a.hom.app a₁ ≫ d.1.map (q.map U) ≫ a.inv.app a₂ by
     rw [← aw, ← hnat, aw, a.hom_inv_id_app]; exact (av _).symm,
    X, d.1.map_comp, hm]
   simp only [aw, c7, ← c.map_comp, bQ, af, av]
 · intro o n l k E D Q P; let u₁ : A := b.2.obj o; let u₂ : A := b.2.obj n
   let z : q.obj u₁ ≅ j₁ := (bX d.1).preimageIso
     ((a.app u₁).symm ≪≫ c.mapIso (b.4.app o) ≪≫ l ≪≫ h.symm)
   let y : q.obj u₂ ≅ j₁ := (bX d.1).preimageIso
     ((a.app u₂).symm ≪≫ c.mapIso (b.4.app n) ≪≫ k ≪≫ h.symm)
   have j : ∀ (x : V) (t : c.obj x ≅ p) (e : x ⟶ s) (w : q.obj (b.2.obj x) ≅ j₁),
    c.map e = t.hom ≫ W →
    d.1.map w.hom = a.inv.app (b.2.obj x) ≫ c.map (b.4.hom.app x) ≫ t.hom ≫ h.inv →
    q.map (b.2.map e) = w.hom ≫ m := by
    intro x t e w hx L; apply d.1.map_injective; rw [d.1.map_comp, L, hm]
    have hnat := a.hom.naturality (b.2.map e); dsimp at hnat
    have F : b.1.map (b.2.map e) = b.4.hom.app x ≫ e ≫ i.inv := by
     have Y : b.1.map (b.2.map e) ≫ i.hom = b.4.hom.app x ≫ e := b.4.hom.naturality e
     rw [← aw, ← Y, aw, i.hom_inv_id, av]
    have h1 : d.1.map (q.map (b.2.map e)) = a.inv.app (b.2.obj x) ≫ c.map (b.1.map (b.2.map e)) ≫
      a.hom.app a₂ := by
     rw [hnat, ← aw, bT, au]
    rw [h1, F, c.map_comp, c.map_comp, hx]; simp only [aw, Iso.inv_hom_id_assoc]
   obtain ⟨G, K, J⟩ := huniq u₁ u₂ z y (b.2.map E) (b.2.map D)
    (j o l E z Q ((bX d.1).map_preimage _))
    (j n k D y P ((bX d.1).map_preimage _))
   refine ⟨(b.4.app o).symm ≪≫ b.1.mapIso G ≪≫ b.4.app n, ?_, ?_⟩
   · dsimp; have F := b.4.hom.naturality D; dsimp at F
     rw [aw, aw, ← F, ← aw (b.1.map G.hom), ← b.1.map_comp, K]; have T := b.4.hom.naturality E
     dsimp at T; rw [T, ← aw, b.4.inv_hom_id_app]; exact au _
   · dsimp; have hnat := a.hom.naturality G.hom; dsimp at hnat
     have R : c.map (b.1.map G.hom) = a.hom.app u₁ ≫ d.1.map (q.map G.hom) ≫ a.inv.app u₂ := by
      rw [← aw, ← hnat, aw, a.hom_inv_id_app]; exact (av _).symm
     rw [c.map_comp, c.map_comp, R, J, d.1.map_comp]
     have N : d.1.map z.hom = a.inv.app u₁ ≫ c.map (b.4.hom.app o) ≫ l.hom ≫ h.inv :=
      (bX d.1).map_preimage _
     have M : d.1.map y.inv = h.hom ≫ k.inv ≫ c.map (b.4.inv.app n) ≫ a.hom.app u₂ := by
      exact ((bX d.1).map_preimage _).trans (by dsimp; simp only [aw])
     rw [N, M]; simp only [aw, c7, Iso.inv_hom_id_assoc]
     rw [← aw (c.map (b.4.inv.app o)), ← c.map_comp, b.4.inv_hom_id_app, c.map_id, au,
      ← c.map_comp, b.4.inv_hom_id_app]
     exact (bq (l.hom ≫ ·) ((bq (k.inv ≫ ·) (zI c n)).trans (av _)))
private lemma eF {B : Type u₁} [Category.{u} B] {T : B} (hT : IsTerminal T) {D : B ⥤ Cat.{u, u}}
 (P : cl D) : cq D := by
 refine ⟨T, hT, fun X => eE (P.4 X) (P.4 T) (P.5 (hT.from X)) (eD P.arity (hT.from X)), fun j => ?_⟩
 let r : a4 P.arity T := (P.4 T).2.obj j; let e : (P.4 T).1.obj r ≅ j := (P.4 T).4.app j
 let i : P.Idx := r.1
 let n : ∀ X : B, (P.arity.obj i ⟶ X) → co D hT j X := fun X f =>
  Quot.mk _ ⟨(P.4 X).1.obj (a5 f), (P.5 (hT.from X)).app (a5 f) ≪≫
    (P.4 T).1.mapIso (a7 (bF i) (hT.hom_ext _ _)) ≪≫ e⟩
 let m : ∀ X : B, co D hT j X → (P.arity.obj i ⟶ X) := fun X =>
  Quot.lift (fun p : (d : D.obj X) × (tO (D.map (hT.from X)) d ≅ j) =>
    let a := (P.4 X).2.obj p.1
    let c : (a8 (hT.from X)).obj a ≅ r := (bX (P.4 T).1).preimageIso
      (((P.5 (hT.from X)).app a).symm ≪≫ (tF (D.map (hT.from X))).mapIso ((P.4 X).4.app p.1) ≪≫
       p.2 ≪≫ e.symm)
    P.arity.map c.inv.1 ≫ a.hom)
   (fun p₁ p₂ h => by
    rcases h with ⟨s, C⟩; dsimp; let a₁ := (P.4 X).2.obj p₁.1
    let a₂ := (P.4 X).2.obj p₂.1; let b := bX (P.4 T).1
    let x : (a8 (hT.from X)).obj a₁ ≅ r := b.preimageIso (((P.5 (hT.from X)).app a₁).symm ≪≫
      (tF (D.map (hT.from X))).mapIso ((P.4 X).4.app p₁.1) ≪≫
      p₁.2 ≪≫ e.symm)
    let w : (a8 (hT.from X)).obj a₂ ≅ r := b.preimageIso (((P.5 (hT.from X)).app a₂).symm ≪≫
      (tF (D.map (hT.from X))).mapIso ((P.4 X).4.app p₂.1) ≪≫
      p₂.2 ≪≫ e.symm)
    have L : w.inv ≫ (a8 (hT.from X)).map ((P.4 X).2.map s.inv) = x.inv := by
     rw [Iso.inv_comp_eq, Iso.eq_comp_inv]; apply b.map_injective
     have N : (P.4 T).1.map x.hom = _ := b.map_preimage _
     have h2 : (P.4 T).1.map w.hom = _ := b.map_preimage _; rw [ae, N, h2]
     have hnat := (P.5 (hT.from X)).hom.naturality ((P.4 X).2.map s.inv); dsimp at hnat
     have hc := (P.4 X).4.hom.naturality s.inv; dsimp at hc
     simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom]
     have M : (P.4 T).1.map ((a8 (hT.from X)).map ((P.4 X).2.map s.inv)) ≫
      (P.5 (hT.from X)).inv.app a₁ =
      (P.5 (hT.from X)).inv.app a₂ ≫ (tF (D.map (hT.from X))).map
        ((P.4 X).1.map ((P.4 X).2.map s.inv)) :=
      (P.5 (hT.from X)).inv.naturality ((P.4 X).2.map s.inv)
     rw [← aw _ ((P.5 (hT.from X)).inv.app a₁), M, aw]
     have hq : (tF (D.map (hT.from X))).map ((P.4 X).1.map ((P.4 X).2.map s.inv)) ≫
      (tF (D.map (hT.from X))).map ((P.4 X).4.hom.app p₁.1) ≫
      p₁.2.hom =
      (tF (D.map (hT.from X))).map ((P.4 X).4.hom.app p₂.1) ≫
      p₂.2.hom := by
      rw [← aw, ← (tF (D.map (hT.from X))).map_comp, hc, ae, aw, ← C,
       ← aw ((tF (D.map (hT.from X))).map s.inv),
       ← (tF (D.map (hT.from X))).map_comp, bQ,
       af, au]
     refine bq ((P.5 (hT.from X)).inv.app a₂ ≫ ·) ?_; have hq' := bq (· ≫ e.inv) hq
     simpa only [aw] using hq'
    have U : x.inv.1 = w.inv.1 ≫ ((P.4 X).2.map s.inv).1 := (bq CommaMorphism.left L).symm
    rw [U, P.arity.map_comp, aw, aa ((P.4 X).2.map s.inv)])
 have A : ∀ (X : B) (f : P.arity.obj i ⟶ X), m X (n X f) = f := fun X f => by
  dsimp [n]; let o : a4 P.arity X := a5 f
  let t : o ≅ (P.4 X).2.obj ((P.4 X).1.obj o) := (P.4 X).3.app o; let b := bX (P.4 T).1
  let c : (a8 (hT.from X)).obj ((P.4 X).2.obj ((P.4 X).1.obj o)) ≅ r :=
   b.preimageIso (((P.5 (hT.from X)).app _).symm ≪≫
    (tF (D.map (hT.from X))).mapIso ((P.4 X).4.app _) ≪≫
    (((P.5 (hT.from X)).app o ≪≫ (P.4 T).1.mapIso (a7 (bF i) (hT.hom_ext _ _)) ≪≫ e) ≪≫ e.symm))
  let Q : r ⟶ (a8 (hT.from X)).obj o := a6 (𝟙 i) (hT.hom_ext _ _)
  have S : c.inv = Q ≫ (a8 (hT.from X)).map t.hom := by
   apply (cancel_epi c.hom).1; refine c.hom_inv_id.trans ?_; symm; apply b.map_injective
   have N : (P.4 T).1.map c.hom = _ := b.map_preimage _; rw [ae, ae, af, N]
   have hnat := (P.5 (hT.from X)).hom.naturality t.hom; dsimp at hnat
   have J := (P.4 X).functor_unitIso_comp o; dsimp; simp only [aw, c6]
   have l : (tF (D.map (hT.from X))).map ((P.4 X).4.hom.app ((P.4 X).1.obj o)) ≫
    (P.5 (hT.from X)).hom.app o ≫
    (P.4 T).1.map (a6 (𝟙 i) (hT.hom_ext _ _) : (a8 (hT.from X)).obj o ⟶ r) ≫
    (P.4 T).1.map Q ≫
    (P.4 T).1.map ((a8 (hT.from X)).map t.hom) =
    (P.5 (hT.from X)).hom.app _ := by
    have W : (a6 (𝟙 i) (hT.hom_ext _ _) : (a8 (hT.from X)).obj o ⟶ r) ≫ Q = 𝟙 _ := a9 _ _ (au (𝟙 i))
    rw [← aw _ ((P.4 T).1.map Q), ← (P.4 T).1.map_comp, W]
    have hid' : (P.4 T).1.map (𝟙 ((a8 (hT.from X)).obj
     o)) ≫ (P.4 T).1.map ((a8 (hT.from X)).map t.hom) =
     (P.4 T).1.map ((a8 (hT.from X)).map t.hom) :=
     (bq (· ≫ _) ((P.4 T).1.map_id _)).trans (au _)
    rw [hid', ← hnat, ← aw, ← (tF (D.map (hT.from X))).map_comp]
    have y : (P.4 X).4.hom.app ((P.4 X).1.obj o) ≫ (P.4 X).1.map t.hom = 𝟙 _ := by
     have h0 := bq (fun k => (P.4 X).4.hom.app ((P.4 X).1.obj o) ≫ k ≫
      (P.4 X).4.inv.app ((P.4 X).1.obj o)) J
     exact (((bq (_ ≫ ·) ((aw _ _ _).trans ((bq (_ ≫ ·) ((P.4 X).4.hom_inv_id_app _)).trans
       (av _)))).symm.trans h0).trans
      ((bq (_ ≫ ·) (au _)).trans ((P.4 X).4.hom_inv_id_app _)))
    exact (bq (· ≫ _) ((bq (tF (D.map (hT.from X))).map y).trans
     ((tF (D.map (hT.from X))).map_id _))).trans (au _)
   exact (bq ((P.5 (hT.from X)).inv.app _ ≫ ·) l).trans ((P.5 (hT.from X)).inv_hom_id_app _)
  have F : c.inv.1 = t.hom.1 := (bq CommaMorphism.left S).trans (au t.hom.1)
  change P.arity.map c.inv.1 ≫ ((P.4 X).2.obj _).hom = f; rw [F]; exact aa t.hom
 have z : ∀ (X : B) (q : co D hT j X), n X (m X q) = q :=
  fun X q => Quot.inductionOn q fun ⟨d, R⟩ => by
   apply bz; let a := (P.4 X).2.obj d
   let b := bX (P.4 T).1
   let c : (a8 (hT.from X)).obj a ≅ r := b.preimageIso (((P.5 (hT.from X)).app a).symm ≪≫
     (tF (D.map (hT.from X))).mapIso ((P.4 X).4.app d) ≪≫
     R ≪≫ e.symm)
   let E : a5 (P.arity.map c.inv.1 ≫ a.hom) ≅ a :=
    a7 ((CostructuredArrow.proj P.arity T).mapIso c).symm rfl
   refine ⟨(P.4 X).1.mapIso E ≪≫ (P.4 X).4.app d, ?_⟩; dsimp
   have hnat := (P.5 (hT.from X)).hom.naturality E.hom; dsimp at hnat
   have H : (a8 (hT.from X)).map E.hom = (a6 (𝟙 i) (hT.hom_ext _ _) : (a8 (hT.from X)).obj
      (a5 (P.arity.map c.inv.1 ≫ a.hom)) ⟶ r) ≫ c.inv :=
    a9 _ _ (au c.inv.1).symm
   have G : (P.4 T).1.map c.inv = e.hom ≫ R.inv ≫
     (tF (D.map (hT.from X))).map ((P.4 X).4.inv.app d) ≫
     (P.5 (hT.from X)).hom.app a := by
    exact (b.map_preimage _).trans (by dsimp; simp only [aw])
   rw [ae, aw]
   have N : (tF (D.map (hT.from X))).map ((P.4 X).1.map E.hom) = (P.5 (hT.from X)).hom.app _ ≫
     (P.4 T).1.map ((a8 (hT.from X)).map E.hom) ≫
     (P.5 (hT.from X)).inv.app a := by
    rw [← aw, ← hnat, aw, (P.5 (hT.from X)).hom_inv_id_app]; exact (av _).symm
   rw [N, H, ae, G]; simp only [aw, c7]
   have Z : (tF (D.map (hT.from X))).map ((P.4 X).4.inv.app d) ≫
    (tF (D.map (hT.from X))).map ((P.4 X).4.hom.app d) = 𝟙 _ := by
    rw [← (tF (D.map (hT.from X))).map_comp, bT, af]
   rw [← aw ((tF (D.map (hT.from X))).map ((P.4 X).4.inv.app d)), Z, au, R.inv_hom_id, av]; congr 2
 have K : (cp D hT j).CorepresentableBy (P.arity.obj i) :=
  { homEquiv := fun {X} => show (P.arity.obj i ⟶ X) ≃ co D hT j X from ⟨n X, m X, A X, z X⟩
    homEquiv_comp := fun {X Y} g f => by
     dsimp [n, cp, essentialFiberMap]; apply bz; refine ⟨((P.5 g).app (a5 f)).symm, ?_⟩
     refine ((tF (D.map (hT.from Y))).mapIso ((P.5 g).app (a5 f))).inv_comp_eq.2 ?_; dsimp
     have V := P.mapIso_comp g (hT.from Y) (a5 f)
     have hfg : g ≫ hT.from Y = hT.from X := hT.hom_ext _ _
     have hmc' : eqToHom (bq (fun φ => φ.toFunctor.obj ((P.4 X).1.obj (a5 f)))
      ((zC D g (hT.from Y)).symm.trans (bq D.map hfg))) ≫
      (P.5 (hT.from X)).hom.app (a5 f) =
      (tF (D.map (hT.from Y))).map ((P.5 g).hom.app (a5 f)) ≫ (P.5 (hT.from Y)).hom.app
        ((a8 g).obj (a5 f)) ≫
       (P.4 T).1.map (eqToHom (CostructuredArrow.map_comp.symm.trans
        (bq (fun h => (a8 h).obj (a5 f)) hfg))) := by
      have : (P.5 (hT.from X)).hom.app (a5 f) = eqToHom (bq (fun h => tO (D.map h) _) hfg.symm) ≫
        (P.5 (g ≫ hT.from Y)).hom.app (a5 f) ≫
        (P.4 T).1.map (eqToHom (bq (fun h => (a8 h).obj (a5 f)) hfg)) := by
       generalize hT.from X = tX at hfg; cases hfg; simp
      rw [this, V]; simp only [aw, ← (P.4 T).1.map_comp, bl]; simp only [← aw, bl, bm, au]
     have l := bq (· ≫ (P.4 T).1.map (a6 (𝟙 i) (hT.hom_ext _ _) :
       (a8 (hT.from X)).obj (a5 f) ⟶ r) ≫ e.hom) hmc'
     simp only [aw] at l ⊢; refine l.trans ?_
     symm; congr 2
     rw [← aw ((P.4 T).1.map (eqToHom _)), ← (P.4 T).1.map_comp]; congr 1
     refine (bq ((P.4 T).1.map) (a9 _ _ ?_))
     simp }
 exact K.isCorepresentable
private lemma eG {B : Type u₁} [Category.{u} B] {D : B ⥤ Cat.{u, u}} (h : cq D) :
 cr D := by
 obtain ⟨T, hT, C, y⟩ := h
 have t : ∀ j : D.obj T, ∃ (w : B) (c : (cp D hT j).CorepresentableBy w)
  (V : D.obj w) (E : tO (D.map (hT.from w)) V ≅ j),
  (show co D hT j w from c.homEquiv (𝟙 w)) = Quot.mk (cn D hT j w) ⟨V, E⟩ := fun j => by
  obtain ⟨w, ⟨c⟩⟩ := (y j).has_corepresentation
  obtain ⟨⟨V, E⟩, hq⟩ := Quot.exists_rep (show co D hT j w from c.homEquiv (𝟙 w))
  exact ⟨w, c, V, E, hq.symm⟩
 choose X c d U s using t
 let a : ∀ (j : D.obj T) {Y : B} (f : X j ⟶ Y),
  tO (D.map (hT.from Y)) (tO (D.map f) (d j)) ≅ j := fun j {Y} f =>
  bp (bq (fun n : D.obj (X j) ⟶ D.obj T => n.toFunctor.obj (d j)) ((zC D f (hT.from Y)).symm.trans
    (bq D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from (X j)))))) ≪≫ U j
 have b : ∀ (j : D.obj T) {Y : B} (f : X j ⟶ Y), (show co D hT j Y from (c j).homEquiv f) =
   Quot.mk (cn D hT j Y) ⟨tO (D.map f) (d j), a j f⟩ :=
  fun j {Y} f => by
   have h0 : (show co D hT j Y from (c j).homEquiv (𝟙 (X j) ≫ f)) =
    essentialFiberMap D hT j f (show co D hT j (X j) from
     (c j).homEquiv (𝟙 (X j))) := (c j).homEquiv_comp f (𝟙 (X j))
   rw [au, s j] at h0; exact h0
 refine ⟨D.obj T, X, d, fun j W Y g e => ?_, fun Y e => ?_⟩
 · have G := C W; have N := C Y; have _ : (tF (D.map (hT.from W))).Faithful := G.1
   have _ : (tF (D.map (hT.from Y))).Faithful := N.1
   have P : g ≫ hT.from Y = hT.from W := hT.hom_ext _ _
   let l : tO (D.map (hT.from Y)) (tO (D.map g) e) ≅ (tF (D.map (hT.from W))).obj e :=
    bp (bq (fun n : D.obj W ⟶ D.obj T => n.toFunctor.obj e)
     ((zC D g (hT.from Y)).symm.trans (bq D.map P)))
   have i : ∀ (u : X j ⟶ W) (q : tO (D.map u) (d j) ⟶ e), (tF (D.map (hT.from Y))).map
     (eqToHom (bq (fun n => n.toFunctor.obj (d j)) (zC D u g)) ≫ (tF (D.map g)).map q) ≫ l.hom =
    (a j (u ≫ g)).hom ≫ (a j u).inv ≫ (tF (D.map (hT.from W))).map q := fun u q => by
    dsimp only [a, l, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv]
    rw [(tF (D.map (hT.from Y))).map_comp, bn, aw]
    have hc : (tF (D.map (hT.from Y))).map ((tF (D.map g)).map q) ≫ eqToHom _ = _ := dr
      ((zC D g (hT.from Y)).symm.trans (bq D.map P)) q
    rw [hc]; simp only [aw, bk, c6]
   refine ⟨?_, ?_⟩
   · rintro ⟨u₁, p⟩ ⟨u₂, x⟩ R; have hfg : u₁ ≫ g = u₂ ≫ g := bq Sigma.fst R
     have o : (a j u₁).inv ≫ (tF (D.map (hT.from W))).map p =
      (a j u₂).inv ≫ (tF (D.map (hT.from W))).map x := by
      have S := i u₁ p; have h2 := i u₂ x
      have Q : eqToHom (bq (fun n => n.toFunctor.obj (d j)) (zC D u₁ g)) ≫ (tF (D.map g)).map p =
       eqToHom (bq (fun n => n.toFunctor.obj (d j)) (bq D.map hfg)) ≫
        eqToHom (bq (fun n => n.toFunctor.obj (d j)) (zC D u₂ g)) ≫
        (tF (D.map g)).map x := by
       exact bx ((c9 _ _ _).2 (Sigma.ext_iff.1 R).2.symm).symm
      replace S := (bq (fun k => (tF (D.map (hT.from Y))).map k ≫ l.hom) Q.symm).trans S
      rw [(tF (D.map (hT.from Y))).map_comp, bn, aw, h2] at S
      have a2 : eqToHom (bq (fun n => tO (D.map (hT.from Y))
       (n.toFunctor.obj (d j))) (bq D.map hfg)) ≫ (a j (u₂ ≫ g)).hom =
       (a j (u₁ ≫ g)).hom := by
       dsimp [a]; rw [← aw, bl]
      rw [← aw, a2] at S; exact (Iso.cancel_iso_hom_left (a j (u₁ ≫ g)) _ _).1 S.symm
     let m : j ⟶ (tF (D.map (hT.from W))).obj e := (a j u₁).inv ≫ (tF (D.map (hT.from W))).map p
     obtain ⟨H, _, K⟩ := (G.2 e m).2 _ _ (a j u₁) (a j u₂) p x (by dsimp [m]; rw [c6])
      (by dsimp [m]; rw [o, c6])
     have hu : u₁ = u₂ := (c j).homEquiv.injective ((b j u₁).trans ((bz ⟨H, by
       rw [K, aw, bQ, av]⟩).trans
       (b j u₂).symm))
     subst hu; refine bu rfl (bw ((tF (D.map (hT.from W))).map_injective ?_))
     exact (Iso.cancel_iso_inv_left (a j u₁) _ _).1 o
   · rintro ⟨f, J⟩
     let m : j ⟶ (tF (D.map (hT.from W))).obj e :=
      (a j f).inv ≫ (tF (D.map (hT.from Y))).map J ≫ l.hom
     obtain ⟨a₁, ρ, α, a0⟩ := (G.2 e m).1
     let u : X j ⟶ W := (c j).homEquiv.symm (Quot.mk _ ⟨a₁, ρ⟩)
     have a1 : Quot.mk _ ⟨tO (D.map u) (d j), a j u⟩ = Quot.mk (cn D hT j W) ⟨a₁, ρ⟩ := by
      exact (b j u).symm.trans ((c j).homEquiv.apply_symm_apply _)
     obtain ⟨H, Z⟩ := ez D hT j W a1; let q : tO (D.map u) (d j) ⟶ e := H.hom ≫ α
     have M : (tF (D.map (hT.from W))).map q = (a j u).hom ≫ m := by dsimp [q]; rw [ae, a0, ← aw, Z]
     let β' : tO (D.map (u ≫ g)) (d j) ⟶ (tF (D.map g)).obj e :=
      eqToHom (bq (fun n => n.toFunctor.obj (d j)) (zC D u g)) ≫ (tF (D.map g)).map q
     let z : j ⟶ (tF (D.map (hT.from Y))).obj (tO (D.map g) e) := m ≫ l.inv
     have r : (tF (D.map (hT.from Y))).map β' = (a j (u ≫ g)).hom ≫ z := by
      dsimp [z]; rw [← aw, Iso.eq_comp_inv]; exact (i u q).trans (by rw [M, Iso.inv_hom_id_assoc])
     have A : (tF (D.map (hT.from Y))).map J = (a j f).hom ≫ z := by dsimp [z, m]; simp
     obtain ⟨θ, _, L⟩ := (N.2 (tO (D.map g) e) z).2 _ _ (a j (u ≫ g)) (a j f) β' J r A
     have F : u ≫ g = f := (c j).homEquiv.injective ((b j (u ≫ g)).trans ((bz ⟨θ, by
       rw [L, aw, bQ, av]⟩).trans
       (b j f).symm))
     refine ⟨⟨u, q⟩, bu F ?_⟩; change HEq β' J
     suffices hs : β' = eqToHom (bq (fun n => n.toFunctor.obj (d j))
      (bq D.map F)) ≫ J from (heq_eqToHom_comp_iff _ _ _).1 (bw hs)
     apply (tF (D.map (hT.from Y))).map_injective
     refine r.trans (Eq.trans ?_ (((tF (D.map (hT.from Y))).map_comp _ _).trans
      (bs (· ≫ ·) (bn (tF (D.map (hT.from Y))) _) A)).symm)
     exact (aw _ (U j).hom z).trans ((bk (bq (fun n : D.obj (X j) ⟶ D.obj Y =>
       tO (D.map (hT.from Y)) (n.toFunctor.obj (d j))) (bq D.map F))
       (bq (fun n : D.obj (X j) ⟶ D.obj T => n.toFunctor.obj (d j)) ((zC D f (hT.from Y)).symm.trans
         (bq D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from (X j))))))
       ((U j).hom ≫ z)).symm.trans
       (bq (eqToHom _ ≫ ·) (aw _ (U j).hom z).symm))
 · let j : D.obj T := tO (D.map (hT.from Y)) e
   let f : X j ⟶ Y := (c j).homEquiv.symm (Quot.mk _ ⟨e, bF j⟩)
   have a3 : Quot.mk _ ⟨tO (D.map f) (d j), a j f⟩ = Quot.mk (cn D hT j Y) ⟨e, bF j⟩ := by
    exact (b j f).symm.trans ((c j).homEquiv.apply_symm_apply _)
   obtain ⟨H, _⟩ := ez D hT j Y a3; exact ⟨j, f, ⟨H⟩⟩

/-- Complete answer to MathOverflow 414012. -/
theorem mathoverflow_414012 {C : Type u} [SmallCategory C]
    (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}) :
    let P₁ : Prop := IsPresheafCategory.{u} (PresheafGrothendieck D)
    let P₂ : Prop := ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)),
      IsIdempotentComplete I ∧
        ∃ Φ : PresheafGrothendieck D ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
          IsFibredEquivalence (PresheafGrothendieck.proj D) (collageRestrict C π) Φ
    let P₃ : Prop := Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor))
    let P₄ : Prop := IsPraStreetFibration (D ⋙ karoubiCatFunctor)
    let P₅ : Prop := HasSmallGenericGenerator (D ⋙ karoubiCatFunctor)
    (P₁ ↔ P₂) ∧ (P₂ ↔ P₃) ∧ (P₃ ↔ P₄) ∧ (P₄ ↔ P₅) := by
 have _ : aq (Cᵒᵖ ⥤ Type u) := dg
 have i : ∀ X : Cᵒᵖ ⥤ Type u, aq ((D ⋙ ch).obj X) := fun X => (bj : aq (Karoubi (D.obj X)))
 let T : Cᵒᵖ ⥤ Type u := (ai Cᵒᵖ).obj PUnit
 have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
  (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
 have s : IsPresheafCategory.{u} (cc D) →
  cr (D ⋙ ch) :=
  fun h => (eu D h).2
 have d : cr (D ⋙ ch) →
  bD (cl (D ⋙ ch)) :=
  et
 have q : bD (cl (D ⋙ ch)) → ∃ (I : Type u) (_ : ar I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)), aq I ∧
    ∃ j : cc D ≌ ((cf C π)ᵒᵖ ⥤ Type u),
     cd (ca D) (ce C π) j := by
  rintro ⟨P⟩; have n : aq P.Idx := ep i P
  obtain ⟨b, ⟨e⟩⟩ := presheafGrothendieck_karoubi_fibredEquivalence D; obtain ⟨a, ⟨c⟩⟩ := eo P
  obtain ⟨t, ⟨g⟩⟩ := collage_presheaf_fibredEquivalence C P.arity
  refine ⟨P.Idx, P.instCategoryIdx, P.arity, n, b.trans (a.symm.trans t), ⟨?_⟩⟩
  refine al (fun R => g.app _ ≪≫ (c.app _).symm ≪≫ (ca (D ⋙ ch)).mapIso
     (a.4.app (b.1.obj R)) ≪≫ e.app R)
   (fun {R1 R2} φ => ?_)
  have m := g.hom.naturality (a.2.map (b.1.map φ)); have k := c.inv.naturality (a.2.map (b.1.map φ))
  have hnε' := bq cb (a.4.hom.naturality (b.1.map φ)); have l := e.hom.naturality φ
  refine (((aw _ _ _).symm.trans (bq (· ≫ _) m)).trans ((aw _ _ _).trans (bq _
   (((aw _ _ _).symm.trans (bq (· ≫ _) k)).trans ((aw _ _ _).trans (bq _
    (((aw _ _ _).symm.trans (bq (· ≫ _) hnε')).trans ((aw _ _ _).trans (bq _ l))))))))).trans ?_
  exact (bq _ (bq _ (aw _ _ _).symm)).trans ((bq _ (aw _ _ _).symm).trans (aw _ _ _).symm)
 have r : (∃ (I : Type u) (_ : ar I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)), aq I ∧
   ∃ j : cc D ≌ ((cf C π)ᵒᵖ ⥤ Type u), cd (ca D) (ce C π) j) →
  IsPresheafCategory.{u} (cc D) := by
  rintro ⟨I, _, π, _, j, _⟩; exact ⟨cf C π, bj, ⟨j⟩⟩
 have p : bD (cl (D ⋙ ch)) →
  cq (D ⋙ ch) :=
  fun ⟨P⟩ => eF hT P
 have o : cq (D ⋙ ch) →
  cr (D ⋙ ch) :=
  eG
 exact ⟨⟨fun h => q (d (s h)), r⟩, ⟨fun h => d (s (r h)), q⟩, ⟨p, fun h => d (o h)⟩,
  ⟨o, fun h => p (d h)⟩⟩

private noncomputable def eH {A : Type u} [ar A] [aq A] : A ≌ ao A := by
 have _ : (toKaroubi A).EssSurj :=
  { mem_essImage := fun P => by
     obtain ⟨Y, i, p, b, a⟩ := IsIdempotentComplete.idempotents_split P.X P.p P.idem
     exact ⟨Y, ⟨
      { hom := ⟨i, by dsimp; rw [au, ← a, ← aw, b, au]⟩
        inv := ⟨p, by dsimp; rw [av, ← a, aw, b, av]⟩
        hom_inv_id := ap _ _ b
        inv_hom_id := ap _ _ a }⟩⟩ }
 have _ : (toKaroubi A).IsEquivalence := {}; exact (toKaroubi A).asEquivalence
private noncomputable def eJ {A E : Type u} [ar A] [ar E] (H : bO A ⟶ bO E) (u : A) :
 (toKaroubi E).obj (tO H u) ≅ (tF (karoubiCatFunctor.map H)).obj ((toKaroubi A).obj u) where
 hom := ⟨𝟙 (tO H u), (au _).trans ((au _).trans (zI (tF H) u))⟩
 inv := ⟨𝟙 (tO H u), (bq (_ ≫ ·) (au _)).trans ((av _).trans (zI (tF H) u))⟩
 hom_inv_id := ap _ _ (av _)
 inv_hom_id := ap _ _ ((au _).trans (zI (tF H) u).symm)
private lemma eK {A E : Cat.{u, u}} {a c : A ⟶ E} (h : a = c)
 {hK : karoubiCatFunctor.map a = karoubiCatFunctor.map c} (u : ao A) :
 (eqToHom (bq (fun b : karoubiCatFunctor.obj A ⟶ karoubiCatFunctor.obj E =>
  b.toFunctor.obj u) hK)).f =
  a.toFunctor.map u.p ≫ eqToHom (bq (fun b : A ⟶ E => b.toFunctor.obj u.X) h) := by
 cases h; exact (av _).symm
private noncomputable def eM {B : Type u₁} [Category.{u} B]
 {D : B ⥤ Cat.{u, u}} (hD : ∀ X : B, aq (D.obj X))
 (P : cl (D ⋙ ch)) :
 cl D :=
 let D' := D ⋙ ch; let c : ∀ X : B, D.obj X ≌ ao (D.obj X) := fun X => @eH (D.obj X) _ (hD X)
 let y : ∀ X : B, (toKaroubi (D.obj X)).FullyFaithful :=
  fun _ => ⟨fun e => e.f, fun _ => rfl, fun _ => rfl⟩
 let d : ∀ ⦃X Y : B⦄ (f : X ⟶ Y) (a : a4 P.arity X), tO (D.map f) ((c X).2.obj ((P.4 X).1.obj a)) ≅
   (c Y).2.obj ((P.4 Y).1.obj ((a8 f).obj a)) :=
  fun {X Y} f a => (y Y).preimageIso (eJ (D.map f) ((c X).2.obj ((P.4 X).1.obj a)) ≪≫
    (tF (D'.map f)).mapIso ((c X).4.app ((P.4 X).1.obj a)) ≪≫
    (P.5 f).app a ≪≫
    ((c Y).4.app ((P.4 Y).1.obj ((a8 f).obj a))).symm)
 have h : ∀ ⦃U V : B⦄ (q : U ⟶ V) (b : a4 P.arity U), (d q b).hom =
   (tF (D.map q)).map ((c U).4.hom.app ((P.4 U).1.obj b)).f ≫ ((P.5 q).hom.app b).f ≫
    ((c V).4.inv.app ((P.4 V).1.obj ((a8 q).obj b))).f :=
  fun ⦃_ _⦄ _ _ => au _
 have n : ∀ (Z : B) {U V : ao (D.obj Z)} (w : U ⟶ V),
  ((c Z).2.map w : (c Z).2.obj U ⟶ (c Z).2.obj V) = ((c Z).4.hom.app U ≫ w ≫ (c Z).4.inv.app V).f :=
  fun Z {U V} w => by
  change ((toKaroubi (D.obj Z)).map ((c Z).2.map w)).f = _; congr 1
  have H : (toKaroubi (D.obj Z)).map ((c Z).2.map w) ≫ (c Z).4.hom.app V = (c Z).4.hom.app U ≫ w :=
   (c Z).4.hom.naturality w
  exact ((av _).symm.trans (bq (_ ≫ ·) ((c Z).4.hom_inv_id_app V).symm)).trans
   ((aw _ _ _).symm.trans ((bq (· ≫ (c Z).4.inv.app V) H).trans (aw _ _ _)))
 { Idx := P.Idx, arity := P.arity, equiv := fun X => (P.4 X).trans (c X).symm
   mapIso := fun {X Y} f => al (d f) fun {a₁ a₂} m => by
    change (tF (D.map f)).map ((c X).2.map ((P.4 X).1.map m)) ≫ (d f a₂).hom =
     (d f a₁).hom ≫ (c Y).2.map ((P.4 Y).1.map ((a8 f).map m))
    refine (bq (· ≫ (d f a₂).hom) (bq (tF (D.map f)).map
     (n X ((P.4 X).1.map m)))).trans (Eq.trans ?_
     (bq ((d f a₁).hom ≫ ·) (n Y ((P.4 Y).1.map ((a8 f).map m))).symm))
    rw [h f a₂, h f a₁]
    change (tF (D.map f)).map (((c X).4.hom.app _).f ≫ ((P.4 X).1.map m).f ≫
      ((c X).4.inv.app _).f) ≫ _ =
     _ ≫ (((c Y).4.hom.app _).f ≫ ((P.4 Y).1.map ((a8 f).map m)).f ≫ ((c Y).4.inv.app _).f)
    refine (bq (· ≫ _) (((tF (D.map f)).map_comp _ _).trans
     (bq (_ ≫ ·) ((tF (D.map f)).map_comp _ _)))).trans ?_
    simp only [aw]
    have M : ∀ (u : ao (D.obj X)), (tF (D.map f)).map ((c X).4.inv.app u).f ≫
      (tF (D.map f)).map ((c X).4.hom.app u).f =
      (tF (D.map f)).map u.p := fun u => by
     rw [← (tF (D.map f)).map_comp]; exact bq (tF (D.map f)).map (bq c5 ((c X).4.inv_hom_id_app u))
    have L : ∀ (v : ao (D.obj Y)), ((c Y).4.inv.app v).f ≫ ((c Y).4.hom.app v).f = v.p := fun v =>
     bq c5 ((c Y).4.inv_hom_id_app v)
    have k := bq c5 ((P.5 f).hom.naturality m); dsimp at k; have E := M ((P.4 X).1.obj a₂)
    have C := L ((P.4 Y).1.obj ((a8 f).obj a₁))
    have x : (tF (D.map f)).map ((P.4 X).1.map m).f ≫ (tF (D.map f)).map ((P.4 X).1.obj a₂).p =
     (tF (D.map f)).map ((P.4 X).1.map m).f :=
     ((tF (D.map f)).map_comp _ _).symm.trans (bq (tF (D.map f)).map (c4 _))
    have t : ((P.5 f).hom.app a₁).f ≫ ((P.4 Y).1.obj ((a8 f).obj a₁)).p =
     ((P.5 f).hom.app a₁).f := c4 _
    have hnP' : (tF (D.map f)).map ((P.4 X).1.map m).f ≫ ((P.5 f).hom.app a₂).f =
     ((P.5 f).hom.app a₁).f ≫ ((P.4 Y).1.map ((a8 f).map m)).f := k
    refine bq (_ ≫ ·) ?_; refine (bq (_ ≫ ·) ((aw _ _ _).symm.trans (bq (· ≫ _) E))).trans ?_
    refine ((aw _ _ _).symm.trans ((bq (· ≫ _) x).trans
     (aw _ ((P.5 f).hom.app a₂).f _).symm)).trans ?_
    refine ((bq (· ≫ _) hnP').trans (aw _ _ _)).trans ?_
    exact (((bq (· ≫ _) t.symm).trans (aw _ _ _)).trans
     (bq (_ ≫ ·) ((bq (· ≫ _) C.symm).trans (aw _ _ _)))).trans
     (aw ((P.5 f).hom.app a₁).f _ _).symm
   mapIso_id := fun X a => by
    have l : ∀ (u : ao (D.obj X)), (eqToHom (bq (fun e : D'.obj X ⟶ D'.obj X => e.toFunctor.obj u)
      (zI D' X))).f =
      (tF (D.map (𝟙 X))).map u.p ≫ eqToHom (bq (fun e : D.obj X ⟶ D.obj X => e.toFunctor.obj u.X)
        (zI D X)) :=
     fun u => eK (zI D X) (hK := zI D' X) u
    change (d (𝟙 X) a).hom = eqToHom _ ≫ (c X).2.map
     ((P.4 X).1.map (eqToHom CostructuredArrow.map_id.symm))
    refine Eq.trans ?_ (bq (eqToHom _ ≫ ·)
     (n X ((P.4 X).1.map (eqToHom CostructuredArrow.map_id.symm))).symm)
    have j : ((P.5 (𝟙 X)).hom.app a).f = (eqToHom (bq (fun e : D'.obj X ⟶ D'.obj X =>
      e.toFunctor.obj ((P.4 X).1.obj a)) (zI D' X))).f ≫
      ((P.4 X).1.map (eqToHom CostructuredArrow.map_id.symm)).f :=
     bq c5 (P.mapIso_id X a)
    rw [h (𝟙 X) a, j]; refine (bq (_ ≫ ·) (aw _ _ _)).trans ((aw _ _ _).symm.trans ?_)
    refine (bq (· ≫ _) ((bq (_ ≫ ·) (l _)).trans ((aw _ _ _).symm.trans ((bq (· ≫ _)
      (((tF (D.map (𝟙 X))).map_comp _ _).symm.trans (bq (tF (D.map (𝟙 X))).map (c4 _)))).trans
      (dr (zI D X) ((c X).4.hom.app _).f))))).trans ?_
    exact aw _ _ _
   mapIso_comp := fun {X Y Z} f g a => by
    have i : ∀ (u : ao (D.obj X)), (eqToHom (bq (fun e : D'.obj X ⟶ D'.obj Z => e.toFunctor.obj u)
      (zC D' f g))).f =
      (tF (D.map (f ≫ g))).map u.p ≫ eqToHom (bq (fun e : D.obj X ⟶ D.obj Z => e.toFunctor.obj u.X)
        (zC D f g)) :=
     fun u => eK (zC D f g) (hK := zC D' f g) u
    change (d (f ≫ g) a).hom = eqToHom _ ≫ (tF (D.map g)).map (d f a).hom ≫
     (d g ((a8 f).obj a)).hom ≫
     (c Z).2.map ((P.4 Z).1.map (eqToHom CostructuredArrow.map_comp.symm))
    refine Eq.trans ?_ (bq (eqToHom _ ≫ ·) (bq (_ ≫ ·) (bq (_ ≫ ·)
     (n Z ((P.4 Z).1.map (eqToHom CostructuredArrow.map_comp.symm))).symm)))
    have o := bq c5 (P.mapIso_comp f g a)
    have K : ∀ (v : ao (D.obj Y)), (tF (D.map g)).map ((c Y).4.inv.app v).f ≫
      (tF (D.map g)).map ((c Y).4.hom.app v).f =
      (tF (D.map g)).map v.p := fun v => by
     rw [← (tF (D.map g)).map_comp]; exact bq (tF (D.map g)).map (bq c5 ((c Y).4.inv_hom_id_app v))
    have J : ∀ (w : ao (D.obj Z)), ((c Z).4.inv.app w).f ≫ ((c Z).4.hom.app w).f = w.p := fun w =>
     bq c5 ((c Z).4.inv_hom_id_app w)
    have hpc' : ((P.5 (f ≫ g)).hom.app a).f = (eqToHom (bq (fun e : D'.obj X ⟶ D'.obj Z =>
      e.toFunctor.obj ((P.4 X).1.obj a)) (zC D' f g))).f ≫
      (tF (D.map g)).map ((P.5 f).hom.app a).f ≫
      ((P.5 g).hom.app ((a8 f).obj a)).f ≫
      ((P.4 Z).1.map (eqToHom CostructuredArrow.map_comp.symm)).f := o
    rw [h (f ≫ g) a, h f a, h g ((a8 f).obj a), hpc']
    refine Eq.trans ?_ (bq (eqToHom _ ≫ ·) (bq (· ≫ _) (((tF (D.map g)).map_comp _ _).trans
      (bq (_ ≫ ·) ((tF (D.map g)).map_comp _ _)))).symm)
    refine ((bq (_ ≫ ·) (aw _ _ _)).trans ((aw _ _ _).symm.trans (bq (· ≫ _)
      ((bq (_ ≫ ·) (i _)).trans ((aw _ _ _).symm.trans
       ((bq (· ≫ _) (((tF (D.map (f ≫ g))).map_comp _ _).symm.trans
        (bq (tF (D.map (f ≫ g))).map (c4 _)))).trans
        (dr (zC D f g) ((c X).4.hom.app _).f))))))).trans ?_
    refine (aw _ _ _).trans (bq (eqToHom _ ≫ ·) ?_)
    have hmid : ∀ {U V F W : D.obj Z} (p : U ⟶ V) (q : V ⟶ F) (r : F ⟶ V) (s : V ⟶ W),
     p ≫ q ≫ r = p → p ≫ s = (p ≫ q) ≫ r ≫ s :=
     fun p q r s G => (bq (· ≫ s) G.symm).trans ((aw p (q ≫ r) s).trans
      ((bq (p ≫ ·) (aw q r s)).trans (aw p q (r ≫ s)).symm))
    have A : (tF (D.map g)).map ((P.5 f).hom.app a).f ≫ (tF (D.map g)).map ((c Y).4.inv.app _).f ≫
     (tF (D.map g)).map ((c Y).4.hom.app _).f =
     (tF (D.map g)).map ((P.5 f).hom.app a).f :=
     (bq (_ ≫ ·) (K _)).trans (((tF (D.map g)).map_comp _ _).symm.trans
      (bq (tF (D.map g)).map (c4 _)))
    have z : ((P.5 g).hom.app ((a8 f).obj a)).f ≫ ((c Z).4.inv.app _).f ≫ ((c Z).4.hom.app _).f =
     ((P.5 g).hom.app ((a8 f).obj a)).f :=
     (bq (_ ≫ ·) (J _)).trans (c4 _)
    refine Eq.trans (bq (_ ≫ ·) ?_) (aw _ _ _).symm
    refine ((aw _ _ _).trans (bq (_ ≫ ·) (aw _ _ _))).trans ?_
    exact (bq (_ ≫ ·) (hmid _ _ _ _ z)).trans
     ((hmid _ _ _ _ A).trans (bq (_ ≫ ·) (aw _ _ _).symm)) }

/-- Fiberwise idempotent-complete simplification. -/
theorem mathoverflow_414012_idempotentComplete {C : Type u} [SmallCategory C]
    (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}) (hD : ∀ X : Cᵒᵖ ⥤ Type u, IsIdempotentComplete (D.obj X)) :
    let P₁ : Prop := IsPresheafCategory.{u} (PresheafGrothendieck D)
    let P₃ : Prop := Nonempty (DisplayedFamilialPresentation D)
    let P₄ : Prop := IsPraStreetFibration D
    let P₅ : Prop := HasSmallGenericGenerator D
    (P₁ ↔ P₃) ∧ (P₃ ↔ P₄) ∧ (P₄ ↔ P₅) := by
 let hT : aU ((ai Cᵒᵖ).obj PUnit) := bY (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
  (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
 obtain ⟨i, e, _, _⟩ := mathoverflow_414012 D
 have g : IsPresheafCategory.{u} (cc D) ↔
  bD (cl D) :=
  ⟨fun h => let ⟨P⟩ := e.1 (i.1 h); ⟨eM hD P⟩, fun ⟨P⟩ => by
    obtain ⟨a, _⟩ := eo P; obtain ⟨b, _⟩ := collage_presheaf_fibredEquivalence C P.arity
    exact ⟨cf C P.arity, bj, ⟨a.symm.trans b⟩⟩⟩
 have d : bD (cl D) ↔ cq D := ⟨fun ⟨P⟩ => eF hT P, fun h => et (eG h)⟩
 have c : cq D ↔ cr D := ⟨eG, fun h => let ⟨P⟩ := et h; eF hT
    P⟩
 exact ⟨g, d, c⟩

private lemma eN {B : Type u₁} [Category.{u} B]
 {I : Type u} [ar I] (π : I ⥤ B) {X Y : B} (f : X ⟶ Y) :
 cs (a8 (S := π) f) := by
 intro a₂ j₁ m; refine ⟨?_, ?_⟩
 · rcases j₁ with ⟨i₁, ⟨⟨⟩⟩, l⟩
   have k : (a8 f).obj (a5 (π.map m.1 ≫ a₂.hom)) =
    ({ left := i₁, right := Discrete.mk PUnit.unit, hom := l } : a4 π Y) := by
    change a5 ((π.map m.1 ≫ a₂.hom) ≫ f) = _
    have hw : (π.map m.1 ≫ a₂.hom) ≫ f = l := (aw _ _ _).trans (aa m); rw [hw]; rfl
   refine ⟨a5 (π.map m.1 ≫ a₂.hom), k, a6 m.1 rfl, a9 _ _ ?_⟩
   simp
 · intro a₁ a₁' h h' e α' j c; rcases a₁ with ⟨i₁, ⟨⟨⟩⟩, n⟩; rcases a₁' with ⟨i, ⟨⟨⟩⟩, g⟩
   have p : i₁ = i := (bq aF h).trans (bq aF h').symm; subst p
   have b : e.1 = eqToHom (bq aF h) ≫ m.1 := by simpa [du] using bq CommaMorphism.left j
   have a : α'.1 = eqToHom (bq aF h') ≫ m.1 := by simpa [du] using bq CommaMorphism.left c
   have d : e.1 = α'.1 := b.trans a.symm
   have o : n = g := (aa e).symm.trans ((bq (fun u => π.map u ≫ a₂.hom) d).trans (aa α')); subst o
   exact ⟨rfl, a9 _ _ ((au α'.1).trans d.symm)⟩
private lemma eO {A w B E : Cat.{u, u}} {q : A ⟶ B} {k : w ⟶ E} (a : A ≅ w) (c : B ≅ E)
 (e : a.hom ≫ k = q ≫ c.hom) (V : cs (tF q)) :
 cs (tF k) := by
 have X : ∀ x : A, tO a.inv (tO a.hom x) = x :=
  fun x => bq (fun l : A ⟶ A => l.toFunctor.obj x) a.hom_inv_id
 have i : ∀ x : w, tO a.hom (tO a.inv x) = x :=
  fun x => bq (fun l : w ⟶ w => l.toFunctor.obj x) a.inv_hom_id
 have W : ∀ y : B, tO c.inv (tO c.hom y) = y :=
  fun y => bq (fun l : B ⟶ B => l.toFunctor.obj y) c.hom_inv_id
 have r : ∀ y : E, tO c.hom (tO c.inv y) = y :=
  fun y => bq (fun l : E ⟶ E => l.toFunctor.obj y) c.inv_hom_id
 have t : a.inv ≫ q = k ≫ c.inv := by
  rw [← av (a.inv ≫ q), ← c.hom_inv_id, ← aw (a.inv ≫ q), aw a.inv, ← e, ← aw, a.inv_hom_id, au]
 have p : ∀ x : A, tO k (tO a.hom x) =
  tO c.hom (tO q x) :=
  fun x => bq (fun l : A ⟶ E => l.toFunctor.obj x) e
 have d : ∀ x : w, tO q (tO a.inv x) =
  tO c.inv (tO k x) :=
  fun x => bq (fun l : w ⟶ B => l.toFunctor.obj x) t
 intro b o G; let m : tO c.inv o ⟶ (tF q).obj (tO a.inv b) := (tF c.inv).map G ≫ eqToHom (d b).symm
 obtain ⟨⟨a₁, h, N, P⟩, huniq⟩ := V (tO a.inv b) m
 refine ⟨⟨tO a.hom a₁, (p a₁).trans ((bq (tO c.hom) h).trans (r o)),
  (tF a.hom).map N ≫ eqToHom (i b), ?_⟩, ?_⟩
 · rw [(tF k).map_comp, bn]; have R := dr e N
   have hcm' : (tF k).map ((tF a.hom).map N) = eqToHom (p a₁) ≫ (tF c.hom).map ((tF q).map N) ≫
     eqToHom (p (tO a.inv b)).symm := by
    simpa [aw] using bq (· ≫ eqToHom (p (tO a.inv b)).symm) R
   rw [hcm', P]; dsimp [m]; simp only [ae, bn, aw]; have S := dr c.inv_hom_id G
   have hBm' : (tF c.hom).map ((tF c.inv).map G) =
    eqToHom (r o) ≫ G ≫ eqToHom (r (tO k b)).symm := by
    simpa [aw] using bq (· ≫ eqToHom (r (tO k b)).symm) S
   rw [hBm']; simp only [← aw, bl]; simp only [aw, bl, bm, av]
 · intro s F U T C z K J
   have n : ∀ (x : w) (D : tO k x = o) (j : x ⟶ b), (tF k).map j = eqToHom D ≫ G →
    (tF q).map ((tF a.inv).map j) =
     eqToHom ((d x).trans (bq (tO c.inv) D)) ≫ m := by
    intro x D j H; have Q := dr t j
    have him' : (tF q).map ((tF a.inv).map j) = eqToHom (d x) ≫ (tF c.inv).map ((tF k).map j) ≫
      eqToHom (d b).symm := by
     simpa [aw] using bq (· ≫ eqToHom (d b).symm) Q
    rw [him', H, ae, bn]; simp only [m, ← aw, bl]
   obtain ⟨h₀, M⟩ := huniq (tO a.inv s) (tO a.inv F) ((d s).trans (bq (tO c.inv) U))
    ((d F).trans (bq (tO c.inv) T))
    ((tF a.inv).map C) ((tF a.inv).map z)
    (n s U C K) (n F T z J)
   have D : s = F := (i s).symm.trans ((bq (tO a.hom) h₀).trans (i F)); refine ⟨D, ?_⟩; subst D
   have : h₀ = rfl := bB _ _; rw [this, bm, au] at M; rw [bm, au]
   have L : ∀ g : s ⟶ b, (tF a.hom).map ((tF a.inv).map g) ≫ eqToHom (i b) =
     eqToHom (i s) ≫ g := fun g => dr a.inv_hom_id g
   have := bq (fun u => (tF a.hom).map u ≫ eqToHom (i b)) M
   rw [L z, L C] at this; exact (cancel_epi (eqToHom (i s))).1 this
private inductive eS : Type u
 | zero : eS
 | one : eS
private instance eT : ar eS.{u} where
 Hom
  | .zero, .zero => PUnit
  | .zero, .one => PUnit
  | .one, .zero => PEmpty
  | .one, .one => PUnit
 id
  | .zero => ⟨⟩
  | .one => ⟨⟩
 comp {x y z} f g := match x, y, z, f, g with
  | .zero, .zero, .zero, _, _ => ⟨⟩
  | .zero, .zero, .one, _, _ => ⟨⟩
  | .zero, .one, .one, _, _ => ⟨⟩
  | .one, .one, .one, _, _ => ⟨⟩
  | .one, .zero, _, f, _ => bA f
  | _, .one, .zero, _, g => bA g
 id_comp {x y} f := by cases x <;> cases y <;> cases f <;> rfl
 comp_id {x y} f := by cases x <;> cases y <;> cases f <;> rfl
 assoc {w x y z} f g h := by cases w <;> cases x <;> cases y <;> cases z <;>
  cases f <;> cases g <;> cases h <;> rfl
private noncomputable def eU {I : Type u} [ar I] {i j : I} (m : i ⟶ j) : eS.{u} ⥤ I where
 obj
  | .zero => i
  | .one => j
 map {x y} f := match x, y, f with
  | .zero, .zero, _ => 𝟙 i
  | .zero, .one, _ => m
  | .one, .one, _ => 𝟙 j
  | .one, .zero, f => bA f
 map_id x := by cases x <;> rfl
 map_comp {x y z} f g := by cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> simp
private def eV {I : Type u} [ar I] (i : I) : aP PUnit.{u + 1} ⥤ I where
 obj _ := i; map _ := 𝟙 i; map_id _ := rfl; map_comp _ _ := (au (𝟙 i)).symm
private lemma eW {B : Type u₁} [Category.{u} B] {I : Type u} [ar I]
 {π : I ⥤ B} {X : B} {a : a4 π X} {i : I} (b : i = a.1)
 {f : π.obj i ⟶ X} (hf : f = eqToHom (bq π.obj b) ≫ a.hom) :
 a5 f = a := by
 rcases a with ⟨j, ⟨⟨⟩⟩, g⟩; change i = j at b; cases b; subst hf; rw [bm, au]; rfl
private lemma f3 {B : Type u₁} [Category.{u} B] {I : Type u} [ar I]
 {π : I ⥤ B} {X : B} {U : Cat.{u, u}} {b a : U ⟶ bO (a4 π X)}
 (h : b = a) {u₁ u₂ : U} (w : u₁ ⟶ u₂) :
 (b.toFunctor.map w).1 = eqToHom (bq (fun c : U ⟶ bO (a4 π X) =>
   (c.toFunctor.obj u₁).1) h) ≫
   (a.toFunctor.map w).1 ≫
   eqToHom (bq (fun c : U ⟶ bO (a4 π X) =>
    (c.toFunctor.obj u₂).1) h).symm := by
 cases h; simp
private noncomputable def f4 {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] {I : Type u} [ar I] (π : I ⥤ B)
 {T : B} (hT : IsTerminal T) (U : Over (bO (a4 π T)))
 {X : B} (b : colimit ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) ⟶ X) :
 U ⟶ (ct (cg π) hT).obj X :=
 let F : U.1 ⥤ a4 π X :=
  { obj := fun u => a5 (colimit.ι ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) u ≫ b)
    map := fun w => a6 (tM U.hom w).1 ((aw _ _ _).symm.trans (bq (· ≫ b)
      (colimit.w ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) w)))
    map_id := fun u => a9 _ _ (bq (fun m => m.1) (zI (tF U.hom) u))
    map_comp := fun d c => a9 _ _ (bq (fun m => m.1) (zC (tF U.hom) d c)) }
 aD (tC F) (bN (ad (fun _ => eW rfl (hT.hom_ext _ _)) (fun u₁ u₂ w => a9 _ _ (by
   have g := du (eW (a := tO U.hom u₁) (f := (F.obj u₁).hom ≫ hT.from X) rfl (hT.hom_ext _ _))
   have e := du (eW (a := tO U.hom u₂) (f := (F.obj u₂).hom ≫ hT.from X) rfl (hT.hom_ext _ _)).symm
   exact ((au (tM U.hom w).1).symm.trans (bq (· ≫ (tM U.hom w).1) g.symm)).trans
    (bq (_ ≫ ·) ((av (tM U.hom w).1).symm.trans (bq ((tM U.hom w).1 ≫ ·) e.symm)))))))
private lemma f5 {B : Type u₁} [Category.{u} B]
 [HasColimitsOfSize.{u, u} B] {I : Type u} [ar I] (π : I ⥤ B)
 {T : B} (hT : aU T) (U : Over (bO (a4 π T)))
 {X Y : B} (a : aW ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) ⟶ X)
 (g : X ⟶ Y) :
 f4 π hT U (a ≫ g) =
  f4 π hT U a ≫ (ct (cg π) hT).map g :=
 aC (bN (ad (fun u => by
   change a5 _ = a5 _
   exact bq a5 (aw (aY ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) u) a g).symm)
  (fun u₁ u₂ w => a9 _ _ (by
   let b : ∀ u, (a5 (aY ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) u ≫ a ≫ g) : a4 π Y) = (a5
     ((aY ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) u ≫ a) ≫ g) :
      a4 π Y) :=
    fun u => bq (a5 : (π.obj (tO U.hom u).1 ⟶ Y) → a4 π Y) (aw _ a g).symm
   have d : (eqToHom (b u₁)).1 = 𝟙 (tO U.hom u₁).1 := (du (b u₁)).trans (bm _ _)
   have c : (eqToHom (b u₂).symm).1 = 𝟙 (tO U.hom u₂).1 := (du (b u₂).symm).trans (bm _ _)
   exact ((au (tM U.hom w).1).symm.trans (bq (· ≫ (tM U.hom w).1) d.symm)).trans
    (bq (_ ≫ ·) ((av (tM U.hom w).1).symm.trans (bq ((tM U.hom w).1 ≫ ·) c.symm)))))))
private def f6 {B : Type u₁} [Category.{u} B] {I : Type u} [ar I] (π : I ⥤ B) {T : B} (hT : aU T)
 (U : Over (bO (a4 π T))) {X : B}
 (a : U ⟶ (ct (cg π) hT).obj X) :
 aQ ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π) where
 pt := X
 ι :=
  { app := fun u =>
     eqToHom (bq π.obj (bq (fun b : U.1 ⟶ bO (a4 π T) =>
      (b.toFunctor.obj u).1) (aE a)).symm) ≫ (a.1.toFunctor.obj u).hom
    naturality := fun {u₁ u₂} w => by
     have d : (a.1.toFunctor.map w).1 = _ := f3 (aE a) w
     have hw : π.map (a.1.toFunctor.map w).1 ≫ (a.1.toFunctor.obj u₂).hom =
      (a.1.toFunctor.obj u₁).hom := aa (a.1.toFunctor.map w)
     have c : π.map (a.1.toFunctor.map w).1 = eqToHom (bq π.obj (bq (fun b : U.1 ⟶ bO (a4 π T) =>
       (b.toFunctor.obj u₁).1) (aE a))) ≫
       π.map (tM U.hom w).1 ≫
       eqToHom (bq π.obj (bq (fun b : U.1 ⟶ bO (a4 π T) =>
        (b.toFunctor.obj u₂).1) (aE a)).symm) :=
      (bq π.map d).trans ((π.map_comp _ _).trans (bs (· ≫ ·)
       (bn π _) ((π.map_comp _ _).trans (bq (_ ≫ ·) (bn π _)))))
     rw [c] at hw
     have e : π.map (tM U.hom w).1 ≫ eqToHom (bq π.obj (bq (fun b : U.1 ⟶ bO (a4 π T) =>
       (b.toFunctor.obj u₂).1) (aE a)).symm) ≫ (a.1.toFunctor.obj u₂).hom =
      eqToHom (bq π.obj (bq (fun b : U.1 ⟶ bO (a4 π T) =>
       (b.toFunctor.obj u₁).1) (aE a)).symm) ≫ (a.1.toFunctor.obj u₁).hom :=
      ej _ ((bq (_ ≫ ·) (aw _ _ _).symm).trans ((aw _ _ _).symm.trans hw))
     exact e.trans (av _).symm }

/-- Strict Weber-type characterization. -/
theorem strictly_displayedFamilial_iff_pra_and_strictDiscreteFibration
    {B : Type u₁} [Category.{u} B] [HasColimitsOfSize.{u, u} B]
    {T : B} (hT : IsTerminal T) (D : B ⥤ Cat.{u, u}) :
    (IsStrictlyDisplayedFamilial D ↔
      (terminalSliceFunctor D hT).IsRightAdjoint ∧
        ∀ X : B, IsStrictDiscreteFibration (D.map (hT.from X)).toFunctor) ∧
    (IsStrictlyDisplayedFamilial D →
      ∀ ⦃X Y : B⦄ (f : X ⟶ Y), IsStrictDiscreteFibration (D.map f).toFunctor) := by
 have b2 : cu D → ∀ ⦃X Y : B⦄ (f : X ⟶ Y), cs (tF (D.map f)) := by
  rintro ⟨I, _, π, ⟨J⟩⟩ X Y f; exact eO (J.app X) (J.app Y) (J.hom.naturality f).symm (eN π f)
 refine ⟨⟨?_, ?_⟩, b2⟩
 · intro h; refine ⟨?_, fun X => b2 h (hT.from X)⟩; obtain ⟨I, _, π, ⟨J⟩⟩ := h; let D₀ := cg π
   let R0 := ct D₀ hT
   let P : Over (bO (D₀.obj T)) → B := fun U =>
    colimit ((tF U.hom) ⋙ CostructuredArrow.proj π T ⋙ π)
   let n : ∀ (U : Over (bO (D₀.obj T))) (X : B), (P U ⟶ X) ≃ (U ⟶ R0.obj X) := fun U X =>
    { toFun := f4 π hT U, invFun := fun l => colimit.desc _ (f6 π hT U l)
      left_inv := fun φ => colimit.hom_ext fun u =>
       (colimit.ι_desc (f6 π hT U _) u).trans (au _)
      right_inv := fun l => aC (bN (ad (fun u => eW (a := l.1.toFunctor.obj u)
        (bq (fun H : U.1 ⟶ bO (a4 π T) =>
         (H.toFunctor.obj u).1) (aE l).symm)
        (colimit.ι_desc (f6 π hT U l) u))
       (fun u₁ u₂ w => a9 _ _ (by
        have h1 : (l.1.toFunctor.map w).1 = _ := f3 (aE l) w
        have hL := du (eW (a := l.1.toFunctor.obj u₁) (bq (fun H : U.1 ⟶ bO (a4 π T) =>
          (H.toFunctor.obj u₁).1) (aE l).symm)
         (colimit.ι_desc (f6 π hT U l) u₁))
        have hR := du (eW (a := l.1.toFunctor.obj u₂) (bq (fun H : U.1 ⟶ bO (a4 π T) =>
          (H.toFunctor.obj u₂).1) (aE l).symm)
         (colimit.ι_desc (f6 π hT U l) u₂)).symm
        symm
        refine (bs (· ≫ ·) hL (bs (· ≫ ·) h1 hR)).trans ?_
        refine ((bq (eqToHom _ ≫ ·) (aw (eqToHom _) _ _)).trans ((bk _ _ _).trans
          ((bq (· ≫ _) (bm _ _)).trans (au _)))).trans ?_
        exact (aw _ _ _).trans ((bq (_ ≫ ·) ((bl _ _).trans (bm _ _))).trans (av _)))))) }
   have b1 : ∀ {U : Over (bO (D₀.obj T))} {X Y : B} (φ : P U ⟶ X) (g : X ⟶ Y),
    n U Y (φ ≫ g) = n U X φ ≫ R0.map g := fun φ g => f5 π hT _ φ g
   let L0 : Over (bO (D₀.obj T)) ⥤ B :=
    { obj := P, map := fun {U1 U2} W => (n U1 (P U2)).symm (W ≫ n U2 _ (𝟙 _))
      map_id := fun U => (n U _).injective (by
       rw [aH, au])
      map_comp := fun {U1 U2 U3} θ1 θ2 => (n U1 _).injective (by
       rw [aH, b1, aH, aw, aw, ← b1, au, aH]) }
   have h7 : L0 ⊣ R0 := aK
    { homEquiv := n, homEquiv_naturality_right := fun φ g => b1 φ g
      homEquiv_naturality_left_symm := fun W l => (n _ _).injective (by
       dsimp only [L0]
       rw [aH, b1, aH, aw, ← b1, au, aH]) }
   let C : Over (bO (D₀.obj T)) ≌ Over (bO (D.obj T)) :=
    { functor := Over.map (J.hom.app T), inverse := Over.map (J.inv.app T)
      unitIso := al (fun U => Over.isoMk (bF U.1) (by
        exact (au _).trans ((aw U.hom _ _).trans
         ((bq (U.hom ≫ ·) (J.hom_inv_id_app T)).trans (av _)))))
       (fun W => aC ((av W.1).trans (au W.1).symm))
      counitIso := al (fun V => Over.isoMk (bF V.1) (by
        exact (au _).trans ((aw V.hom _ _).trans ((bq (V.hom ≫ ·) (J.inv_hom_id_app T)).trans
          (av _))).symm))
       (fun W => aC ((av W.1).trans (au W.1).symm)) }
   let e0 : R0 ⋙ C.1 ≅ ct D hT := al
     (fun X => Over.isoMk (J.app X) (J.hom.naturality (hT.from X)).symm)
     (fun f => aC (J.hom.naturality f))
   have h6 : (C.2 ⋙ L0) ⊣ (R0 ⋙ C.1) := C.symm.toAdjunction.comp h7
   exact ⟨C.2 ⋙ L0, ⟨h6.ofNatIsoRight e0⟩⟩
 · rintro ⟨⟨L, ⟨t⟩⟩, a3⟩; let I : Type u := D.obj T; let R := ct D hT
   let c : I → Over (bO I) := fun i => Over.mk (tC (eV i))
   let b : ∀ (i : I) (X : B),
    (L.obj (c i) ⟶ X) ≃ { a : D.obj X // (tF (D.map (hT.from X))).obj a = i } :=
    fun i X => (t.homEquiv (c i) X).trans
     { toFun := fun l => ⟨l.1.toFunctor.obj ⟨⟨⟩⟩, bq (fun H : bO (aP PUnit.{u + 1}) ⟶ bO I =>
         H.toFunctor.obj ⟨⟨⟩⟩) (aE l)⟩
       invFun := fun a => aD (tC (eV a.1)) (bN (ad (fun ⟨⟨⟩⟩ => a.2) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ =>
          ((tF (D.map (hT.from X))).map_id a.1).trans ((bq (eqToHom a.2 ≫ ·) (au _)).trans
            ((bl _ _).trans (bm _ _))).symm)))
       left_inv := fun l => aC (bN (ad (fun ⟨⟨⟩⟩ => rfl) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ m => by
         have hm : m = 𝟙 (Discrete.mk PUnit.unit) := (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _; rw [hm]
         exact ((au _).symm.trans (bq (𝟙 _ ≫ ·) ((l.1.toFunctor.map_id _).symm.trans
           (av _).symm))))))
       right_inv := fun ⟨_, _⟩ => rfl }
   have K : ∀ (i : I) {X Y : B} (f : L.obj (c i) ⟶ X) (g : X ⟶ Y),
    ((b i Y) (f ≫ g)).1 = tO (D.map g) ((b i X) f).1 :=
    fun i {_ _} f g => by
    exact bq (fun H => H.1.toFunctor.obj ⟨⟨⟩⟩) (t.homEquiv_naturality_right f g)
   let s : ∀ {i j : I}, (i ⟶ j) → Over (bO I) := fun m => Over.mk (tC (eU m))
   let A : ∀ {i j : I} (m : i ⟶ j), c i ⟶ s m := fun {i _} _ =>
    aD ({ obj := fun _ => eS.zero, map := fun _ => ⟨⟩ } : aP PUnit.{u + 1} ⥤ eS.{u}).toCatHom
     (bN (ad (fun ⟨⟨⟩⟩ => rfl) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ =>
      ((au _).trans (av _)).symm)))
   let e : ∀ {i j : I} (m : i ⟶ j), c j ⟶ s m := fun {_ j} _ =>
    aD ({ obj := fun _ => eS.one, map := fun _ => ⟨⟩ } : aP PUnit.{u + 1} ⥤ eS.{u}).toCatHom
     (bN (ad (fun ⟨⟨⟩⟩ => rfl) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ =>
      ((au _).trans (av _)).symm)))
   let M : (eS.zero : bO eS.{u}) ⟶ eS.one := ⟨⟩
   have G : ∀ {i j : I} (m : i ⟶ j) (X : B),
    bE (fun (l : s m ⟶ R.obj X) => e m ≫ l) := fun {i j} m X => by
    have hq := a3 X; let q := (tF (D.map (hT.from X))); refine ⟨fun a1 Z h => ?_, fun W => ?_⟩
    · have h3 : a1.1.toFunctor.obj .one = Z.1.toFunctor.obj .one :=
       bq (fun H : c j ⟶ R.obj X => H.1.toFunctor.obj ⟨⟨⟩⟩) h
      have a2 : ∀ l : s m ⟶ R.obj X, ∃ (h0 : q.obj (l.1.toFunctor.obj .zero) = i)
        (h1 : q.obj (l.1.toFunctor.obj .one) = j),
        q.map (l.1.toFunctor.map M) =
         eqToHom h0 ≫ m ≫ eqToHom h1.symm := fun l =>
       ⟨bq (fun H : bO eS.{u} ⟶ bO I => H.toFunctor.obj .zero) (aE l),
        bq (fun H : bO eS.{u} ⟶ bO I => H.toFunctor.obj .one) (aE l),
        by
         exact ek _ _ (dr (aE l) M)⟩
      obtain ⟨j5, h4, h9⟩ := a2 a1; obtain ⟨h5, j6, h8⟩ := a2 Z
      have hm2' : q.map (Z.1.toFunctor.map M ≫
       eqToHom h3.symm) = eqToHom h5 ≫ m ≫ eqToHom h4.symm := by
       refine ((zC q _ _).trans (bs (· ≫ ·) h8 (bn q _))).trans ?_; rw [aw, aw, bl]
      obtain ⟨h0, j4⟩ := (hq (a1.1.toFunctor.obj .one) (m ≫ eqToHom h4.symm)).2
       _ _ j5 h5 _ _ h9 hm2'
      refine aC (bN (ad (fun x => match x with | .zero => h0 | .one => h3) (fun x y f => by
        cases x <;> cases y <;> cases f
        · exact (a1.1.toFunctor.map_id eS.zero).trans ((bq (eqToHom _ ≫ ·) ((bq (· ≫ eqToHom _)
            (Z.1.toFunctor.map_id eS.zero)).trans (au _))).trans
            ((bl _ _).trans (bm _ _))).symm
        · exact j4.symm
        · exact (a1.1.toFunctor.map_id eS.one).trans ((bq (eqToHom _ ≫ ·) ((bq (· ≫ eqToHom _)
            (Z.1.toFunctor.map_id eS.one)).trans (au _))).trans
            ((bl _ _).trans (bm _ _))).symm)))
    · let a₁ : D.obj X := W.1.toFunctor.obj ⟨⟨⟩⟩
      have h1 : q.obj a₁ = j := bq (fun H : bO (aP PUnit.{u + 1}) ⟶ bO I =>
        H.toFunctor.obj ⟨⟨⟩⟩) (aE W)
      obtain ⟨a0, h0, α, d0⟩ := (hq a₁ (m ≫ eqToHom h1.symm)).1
      let l : s m ⟶ R.obj X := aD (tC (eU α)) (bN (ad
        (fun x => match x with | .zero => h0 | .one => h1)
        (fun x y f => by
         cases x <;> cases y <;> cases f
         · exact (zI q a0).trans ((bq (eqToHom h0 ≫ ·) (au _)).trans ((bl _ _).trans (bm _ _))).symm
         · exact d0
         · exact (zI q a₁).trans ((bq (eqToHom h1 ≫ ·) (au _)).trans
            ((bl _ _).trans (bm _ _))).symm)))
      refine ⟨l, aC (bN (ad (fun ⟨⟨⟩⟩ => rfl) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f => by
        have hf : f = 𝟙 (Discrete.mk PUnit.unit) := (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _; rw [hf]
        exact (au (𝟙 a₁)).symm.trans (bq (𝟙 a₁ ≫ ·) ((av (𝟙 a₁)).symm.trans (bq (· ≫ 𝟙 a₁)
          (W.1.toFunctor.map_id _).symm))))))⟩
   have _ : ∀ {i j : I} (m : i ⟶ j), IsIso (L.map (e m)) := fun {i j} m => by
    have h2 : ∀ X : B, bE (fun (g : L.obj (s m) ⟶ X) => L.map (e m) ≫ g) := fun X => by
      have Q : ∀ g : L.obj (s m) ⟶ X, t.homEquiv (c j) X (L.map (e m) ≫ g) =
        e m ≫ t.homEquiv (s m) X g := fun g => by
       have h0 := t.homEquiv_naturality_left_symm (e m) (t.homEquiv (s m) X g); rw [aI] at h0
       exact (bq (t.homEquiv (c j) X) h0).symm.trans ((t.homEquiv (c j) X).apply_symm_apply _)
      refine ⟨fun g1 g2 hg => (t.homEquiv (s m) X).injective ((G m X).1
       ((Q g1).symm.trans ((bq _ hg).trans (Q g2)))), fun f => ?_⟩
      obtain ⟨l, hψ⟩ := (G m X).2 (t.homEquiv (c j) X f)
      exact ⟨(t.homEquiv (s m) X).symm l, (t.homEquiv (c j) X).injective
       ((Q _).trans ((bq (e m ≫ ·) (aH _ l)).trans hψ))⟩
    obtain ⟨r, hr⟩ := (h2 (L.obj (c j))).2 (𝟙 _); have hr' : L.map (e m) ≫ r = 𝟙 _ := hr
    exact ⟨⟨r, hr', (h2 (L.obj (s m))).1 ((aw _ _ _).symm.trans ((bq (· ≫ _) hr').trans
      ((au _).trans (av _).symm)))⟩⟩
   have o : ∀ {i j : I} (m : i ⟶ j) {X : B} (g : L.obj (c j) ⟶ X),
    ∃ α : ((b i X) (L.map (A m) ≫ inv (L.map (e m)) ≫ g)).1 ⟶ ((b j X) g).1,
     (tF (D.map (hT.from X))).map α = eqToHom ((b i X) (L.map (A m) ≫ inv (L.map (e m)) ≫ g)).2 ≫
       m ≫ eqToHom ((b j X) g).2.symm := fun {i j} m {X} g => by
    let l : s m ⟶ R.obj X := t.homEquiv (s m) X (inv (L.map (e m)) ≫ g)
    have e2 : t.homEquiv (c i) X (L.map (A m) ≫ inv (L.map (e m)) ≫ g) = A m ≫ l := by
     have := t.homEquiv_naturality_left_symm (A m) l; dsimp [l] at this ⊢; rw [aI] at this
     exact (bq (t.homEquiv (c i) X) this).symm.trans ((t.homEquiv (c i) X).apply_symm_apply _)
    have e1 : t.homEquiv (c j) X g = e m ≫ l := by
     have := t.homEquiv_naturality_left_symm (e m) l; dsimp [l] at this ⊢
     rw [aI, IsIso.hom_inv_id_assoc] at this
     exact (bq (t.homEquiv (c j) X) this).symm.trans ((t.homEquiv (c j) X).apply_symm_apply _)
    have j2 : ((b i X) (L.map (A m) ≫ inv (L.map (e m)) ≫ g)).1 = l.1.toFunctor.obj .zero :=
     bq (fun H => H.1.toFunctor.obj ⟨⟨⟩⟩) e2
    have j1 : ((b j X) g).1 = l.1.toFunctor.obj .one := bq (fun H => H.1.toFunctor.obj ⟨⟨⟩⟩) e1
    refine ⟨eqToHom j2 ≫ l.1.toFunctor.map M ≫ eqToHom j1.symm, ?_⟩
    refine (((tF (D.map (hT.from X))).map_comp _ _).trans (bs (· ≫ ·) (bn _ _)
      (((tF (D.map (hT.from X))).map_comp _ _).trans (bq (_ ≫ ·) (bn _ _))))).trans ?_
    have hc := dr (aE l) M
    have hc' : (tF (D.map (hT.from X))).map (l.1.toFunctor.map M) =
     eqToHom (bq (fun H : bO eS.{u} ⟶ bO I => H.toFunctor.obj .zero) (aE l)) ≫ m ≫
     eqToHom (bq (fun H : bO eS.{u} ⟶ bO I => H.toFunctor.obj .one) (aE l)).symm := ek _ _ hc
    rw [hc']
    exact ((bq (_ ≫ ·) (aw _ _ _)).trans (bk _ _ _)).trans (bq (_ ≫ ·)
     ((aw _ _ _).trans (bq (m ≫ ·) (bl _ _))))
   have F : ∀ {i j : I} (m : i ⟶ j) {X : B} (f : L.obj (c i) ⟶ X)
    (g : L.obj (c j) ⟶ X) (α : ((b i X) f).1 ⟶ ((b j X) g).1),
    (tF (D.map (hT.from X))).map α = eqToHom ((b i X) f).2 ≫ m ≫ eqToHom ((b j X) g).2.symm →
    L.map (A m) ≫ inv (L.map (e m)) ≫ g = f := fun {i j} m {X} f g α d0 => by
    obtain ⟨c2, S⟩ := o m g
    obtain ⟨h₀, _⟩ := (a3 X ((b j X) g).1 (m ≫ eqToHom ((b j X) g).2.symm)).2
     _ _ ((b i X) _).2 ((b i X) f).2 c2 α
     (by simpa [aw] using S) (by simpa [aw] using d0)
    exact (b i X).injective (bt h₀)
   let π : I ⥤ B :=
    { obj := fun i => L.obj (c i), map := fun m => L.map (A m) ≫ inv (L.map (e m))
      map_id := fun i => (av _).symm.trans
       ((aw (L.map (A (𝟙 i))) (inv (L.map (e (𝟙 i)))) (𝟙 _)).trans
       (F (𝟙 i) (𝟙 (L.obj (c i))) (𝟙 (L.obj (c i))) (𝟙 ((b i _ (𝟙 _)).1)) (by simp)))
      map_comp := fun {i j k} m₁ m₂ => by
       have hg := aw (L.map (A m₁)) (inv (L.map (e m₁))) (L.map (A m₂) ≫ inv (L.map (e m₂)))
       obtain ⟨c0, e3⟩ := o m₂ (𝟙 (L.obj (c k)))
       obtain ⟨c1, e4⟩ := o m₁ (L.map (A m₂) ≫ inv (L.map (e m₂)) ≫ 𝟙 _)
       have j0 := F (m₁ ≫ m₂)
        (L.map (A m₁) ≫ inv (L.map (e m₁)) ≫ L.map (A m₂) ≫ inv (L.map (e m₂)) ≫ 𝟙 _)
        (𝟙 (L.obj (c k))) (c1 ≫ c0) (by
         rw [ae, e4, e3]
         simp)
       simpa [aw, av] using j0 }
   have E : ∀ X : B, (tF (D.map (hT.from X))).Faithful := fun X =>
    ⟨fun {x1 x2} {f1 f2} hf => by
     obtain ⟨h₀, c3⟩ := (a3 X x2 ((tF (D.map (hT.from X))).map f1)).2
      x1 x1 rfl rfl f1 f2 (by simp) (by simp [hf])
     have : h₀ = rfl := bB _ _
     simpa [this] using c3.symm⟩
   have z : ∀ (X : B) {a₁ a₂ : a4 π X} (u : a₁ ⟶ a₂),
    ∃! α : ((b a₁.1 X) a₁.hom).1 ⟶ ((b a₂.1 X) a₂.hom).1, (tF (D.map (hT.from X))).map α =
      eqToHom ((b a₁.1 X) a₁.hom).2 ≫ u.1 ≫
       eqToHom ((b a₂.1 X) a₂.hom).2.symm := fun X {a₁ a₂} u => by
    have hw : L.map (A u.1) ≫ inv (L.map (e u.1)) ≫ a₂.hom = a₁.hom := by simpa [π, aw] using aa u
    obtain ⟨c2, S⟩ := o u.1 a₂.hom
    refine ⟨eqToHom (bq (fun f => ((b a₁.1 X) f).1) hw.symm) ≫ c2, ?_, ?_⟩
    · refine (((tF (D.map (hT.from X))).map_comp _ _).trans (bs (· ≫ ·) (bn _ _) S)).trans ?_
      exact bk _ _ _
    · intro α' f0; apply (E X).map_injective
      exact f0.trans ((((tF (D.map (hT.from X))).map_comp _ _).trans
       (bs (· ≫ ·) (bn _ _) S)).trans (bk _ _ _)).symm
   let d2 : ∀ X : B, a4 π X ⥤ D.obj X := fun X =>
    { obj := fun a => ((b a.1 X) a.hom).1, map := fun u => (z X u).choose
      map_id := fun a => (E X).map_injective (by
       rw [(z X (𝟙 a)).choose_spec.1]
       simp)
      map_comp := fun u₁ u₂ => (E X).map_injective (by
       rw [(z X (u₁ ≫ u₂)).choose_spec.1, ae, (z X u₁).choose_spec.1, (z X u₂).choose_spec.1]
       simp) }
   let N : ∀ X : B, D.obj X ⥤ a4 π X := fun X =>
    { obj := fun a => a5 ((b (tO (D.map (hT.from X)) a) X).symm ⟨a, rfl⟩)
      map := fun {a₁ a₂} α => a6 ((tF (D.map (hT.from X))).map α) (by
        dsimp [π]; rw [aw]
        exact F ((tF (D.map (hT.from X))).map α) ((b _ X).symm ⟨a₁, rfl⟩) ((b _ X).symm ⟨a₂, rfl⟩)
         (eqToHom (bq Subtype.val ((b _ X).apply_symm_apply ⟨a₁, rfl⟩)) ≫ α ≫
          eqToHom (bq Subtype.val ((b _ X).apply_symm_apply ⟨a₂, rfl⟩)).symm)
         (by rw [zC (tF _), zC (tF _), bn, bn]))
      map_id := fun a => a9 _ _ ((tF (D.map (hT.from X))).map_id a)
      map_comp := fun c1 c0 => a9 _ _ ((tF (D.map (hT.from X))).map_comp c1 c0) }
   refine ⟨I, bj, π, ⟨al (fun X =>
     { hom := (tC (d2 X)), inv := (tC (N X))
       hom_inv_id :=
        let ho : ∀ a : a4 π X, ((N X).obj ((d2 X).obj a) : a4 π X) = a :=
         fun a => eW (π := π) (a := a) ((b a.1 X) a.hom).2 (by
          have g0 : ∀ (i0 : I) (p :
           { d : D.obj X // (tF (D.map (hT.from X))).obj d = i0 }),
             (b (tO (D.map (hT.from X)) p.1) X).symm ⟨p.1, rfl⟩ =
              eqToHom (bq π.obj p.2) ≫ (b i0 X).symm p := by
           rintro i0 ⟨d₀, g3⟩; change tO (D.map (hT.from X)) d₀ = i0 at g3
           cases g3; exact (au _).symm
          exact (g0 a.1 ((b a.1 X) a.hom)).trans
           (bq (eqToHom _ ≫ ·) ((b a.1 X).symm_apply_apply a.hom)))
        bN (ad ho (fun a₁ a₂ u => a9 _ _ (((z X u).choose_spec.1).trans (bs (· ≫ ·)
           (du (ho a₁)).symm
           (bq (u.1 ≫ ·) (du (ho a₂).symm).symm)))))
       inv_hom_id := bN (ad (fun a => bq Subtype.val ((b _ X).apply_symm_apply ⟨a, rfl⟩))
        (fun a₁ a₂ α => (E X).map_injective (by
         change (tF (D.map (hT.from X))).map (z X ((N X).map α)).choose =
          (tF (D.map (hT.from X))).map (eqToHom _ ≫ α ≫ eqToHom _)
         rw [(z X ((N X).map α)).choose_spec.1]
         refine (Eq.trans ?_ (((tF (D.map (hT.from X))).map_comp _ _).trans (bs (· ≫ ·) (bn _ _)
           (((tF (D.map (hT.from X))).map_comp _ _).trans (bq (_ ≫ ·) (bn _ _))))).symm)
         rfl))) })
    (fun {X Y} f => bN (ad (fun a => K a.1 a.hom f) (fun a₁ a₂ u => (E Y).map_injective (by
      have hR := (z Y ((a8 f).map u)).choose_spec.1; have hL := (z X u).choose_spec.1
      have d1 := ((zC D f (hT.from Y)).symm.trans
       (bq D.map (hT.hom_ext (f ≫ hT.from Y) (hT.from X))))
      have hc := dr d1 (z X u).choose
      refine hR.trans (Eq.trans ?_ (((tF (D.map (hT.from Y))).map_comp _ _).trans
       (bs (· ≫ ·) (bn _ _) (((tF (D.map (hT.from Y))).map_comp _ _).trans
         (bq (_ ≫ ·) (bn _ _))))).symm)
      have hmid : (tF (D.map (hT.from Y))).map ((tF (D.map f)).map (z X u).choose) ≫
       eqToHom (bq (tO (D.map (hT.from Y))) (K a₂.1 a₂.hom f).symm) =
       eqToHom (bq (fun φ => φ.toFunctor.obj ((b a₁.1 X) a₁.hom).1) d1) ≫
       (tF (D.map (hT.from X))).map (z X u).choose ≫
       eqToHom ((bq (fun φ => φ.toFunctor.obj ((b a₂.1 X) a₂.hom).1)
        d1.symm).trans (bq (tO (D.map (hT.from Y))) (K a₂.1 a₂.hom f).symm)) := by
       have j3 := ek _ _ hc; exact (bq (· ≫ _) j3).trans (by rw [aw, aw, bl])
      refine Eq.trans ?_ (bq (eqToHom _ ≫ ·) (hmid.trans (bq (eqToHom _ ≫ ·) (bq (· ≫ _) hL))).symm)
      exact ((bk _ _ _).trans ((bq (eqToHom _ ≫ ·) (aw _ _ _)).trans
        ((bk _ _ _).trans (bq (eqToHom _ ≫ ·) ((aw u.1 _ _).trans
          (bq (u.1 ≫ ·) (bl _ _))))))).symm))))⟩⟩

private lemma f7 (S : Type u) :
 aq (aP S) :=
 ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, au _, bB _ _⟩⟩
private lemma f8 {B : Type u₁} [Category.{u} B] {T : B} (hT : IsTerminal T) (G : B ⥤ Type u) :
 cA G ↔
  bD (cl (G ⋙ cv)) := by
 constructor
 · rintro ⟨I, A, ⟨e⟩⟩; let _ : ar (aP I) := bj; let π : aP I ⥤ B := aN A
   refine ⟨{
    Idx := aP I, arity := π
    equiv := fun X =>
     { functor :=
        { obj := fun a => Discrete.mk ((e.hom.app X)
           (show (cw A).obj X from (⟨a.1.as, a.hom⟩ : (i : I) × (A i ⟶ X))))
          map := fun {a₁ a₂} m => eqToHom (by
           have hi : a₁.1 = a₂.1 := aO (m.1.eq); rcases a₁ with ⟨⟨i₁⟩, ⟨⟨⟩⟩, r⟩
           rcases a₂ with ⟨⟨i₂⟩, ⟨⟨⟩⟩, L⟩; have hi' : i₁ = i₂ := m.1.eq; subst hi'
           have H : m.1 = 𝟙 (Discrete.mk i₁) := bB _ _
           have J : r = L := by have := aa m; rw [H, π.map_id, au] at this; exact this.symm
           subst J; rfl)
          map_id := fun _ => (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _
          map_comp := fun _ _ => (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _ }
       inverse := aN fun y =>
        let p : (i : I) × (A i ⟶ X) := show (i : I) × (A i ⟶ X) from e.inv.app X y
        (a5 (show π.obj (Discrete.mk p.1) ⟶ X from p.2))
       unitIso := al (fun a => by
         let w : (cw A).obj X := (⟨a.1.as, a.hom⟩ : (i : I) × (A i ⟶ X))
         have C : (show (i : I) × (A i ⟶ X) from (e.inv.app X) ((e.hom.app X) w)) =
          ⟨a.1.as, a.hom⟩ :=
          ac (e.hom_inv_id_app X) w
         exact bp (eW (a := a) (bq (fun q : (i : I) × (A i ⟶ X) => Discrete.mk q.1) C) (by
           change (show (i : I) × (A i ⟶ X) from (e.inv.app X) ((e.hom.app X) w)).2 = _
           generalize (show (i : I) × (A i ⟶ X) from (e.inv.app X) ((e.hom.app X) w)) = q at C
           cases C; exact (au _).symm)).symm)
        (fun _ => a9 _ _ (bB _ _))
       counitIso := al (fun ⟨y⟩ => bp (aO (by exact ac (e.inv_hom_id_app X) y)))
        (fun _ => bB _ _) }
    mapIso := fun {X Y} f => al (fun a => bp (aO (by exact (ac (e.hom.naturality f)
       (show (cw A).obj X from (⟨a.1.as, a.hom⟩ : (i : I) × (A i ⟶ X)))).symm)))
     (fun _ => bB _ _)
    mapIso_id := fun _ _ => bB _ _
    mapIso_comp := fun ⦃_ _ _⦄ _ _ _ => bB _ _ }⟩
 · rintro ⟨P⟩; obtain ⟨o, b, _, k⟩ := eF hT P
   have t : ∀ s : G.obj o, ∃ (N : B), bD ((cp (G ⋙ cv) b (Discrete.mk s)).CorepresentableBy N) :=
    fun s => (k (Discrete.mk s)).has_corepresentation
   choose A K using t
   let d : ∀ s : G.obj o, (cp (G ⋙ cv) b (Discrete.mk s)).CorepresentableBy
     (A s) := fun s => (K s).some
   let c : ∀ (s : G.obj o) (X : B), co (G ⋙ cv) b (Discrete.mk s) X ≃
     { x : G.obj X // G.map (b.from X) x = s } := fun s X =>
    { toFun := Quot.lift (fun p => ⟨p.1.as, p.2.hom.eq⟩) (fun p₁ p₂ h => by
        rcases h with ⟨E, _⟩
        exact bt (E.hom.eq))
      invFun := fun x => Quot.mk _ ⟨Discrete.mk x.1, Discrete.eqToIso x.2⟩
      left_inv := Quot.ind fun ⟨⟨x⟩, _⟩ => bz ⟨bF _, (fun (x y : Discrete.Hom _ _) => match x, y with | ⟨_⟩, ⟨_⟩ => rfl) _ _⟩
      right_inv := fun ⟨_, _⟩ => rfl }
   refine ⟨G.obj o, A, ⟨al (fun X => show (cw A).obj X ≅ G.obj X from
     aJ (show ((s : G.obj o) × (A s ⟶ X)) ≃ G.obj X from
     { toFun := fun p => (c p.1 X (show co _ b _ X from (d p.1).homEquiv p.2)).1
       invFun := fun x => ⟨G.map (b.from X) x, (d (G.map (b.from X) x)).homEquiv.symm
         (show (cp (G ⋙ cv) b (Discrete.mk (G.map (b.from X) x))).obj X from (c _ X).symm ⟨x, rfl⟩)⟩
       left_inv := fun ⟨s, f⟩ => by
        have D : G.map (b.from X) (c s X ((d s).homEquiv f)).1 = s := (c s X ((d s).homEquiv f)).2
        refine bu D ?_; set y := (c s X ((d s).homEquiv f)).1
        have l : ∀ (j : G.obj o) (F : j = s) (z : G.map (b.from X) y = j),
         HEq ((d j).homEquiv.symm ((c j X).symm ⟨y, z⟩)) f := by
         rintro j rfl z; refine bw ?_
         have : (⟨y, z⟩ : { x : G.obj X // G.map (b.from X) x = j }) =
          c j X (show co _ b _ X from (d j).homEquiv f) :=
          bt rfl
         rw [this, aI]; exact (d j).homEquiv.symm_apply_apply f
        exact l _ D rfl
       right_inv := fun x => by
        dsimp
        have M := (d (G.map (b.from X) x)).homEquiv.apply_symm_apply (show (cp (G ⋙ cv) b
          (Discrete.mk (G.map (b.from X) x))).obj X from (c _ X).symm ⟨x, rfl⟩)
        exact bq Subtype.val ((bq (c _ X) M).trans ((c _ X).apply_symm_apply ⟨x, rfl⟩)) }))
    (fun {X Y} g => cN.{u} (fun p => by
     rcases (show (s : G.obj o) × (A s ⟶ X) from p) with ⟨s, f⟩
     have n : (show co _ b _ Y from (d s).homEquiv (f ≫ g)) =
      essentialFiberMap (G ⋙ cv) b (Discrete.mk s) g (show co _ b _ X from (d s).homEquiv f) :=
      (d s).homEquiv_comp g f
     change (c s Y (show co _ b _ Y from (d s).homEquiv (f ≫ g))).1 =
      G.map g (c s X (show co _ b _ X from (d s).homEquiv f)).1
     rw [n]
     obtain ⟨⟨⟨x⟩, _⟩, hq⟩ := Quot.exists_rep (show co (G ⋙
      cv) b (Discrete.mk s) X from (d s).homEquiv f)
     rw [← hq]; rfl))⟩⟩

/-- Discrete Carboni-Johnstone and Henry specialization. -/
theorem discrete_presheafGrothendieck_iff_familiallyRepresentable
    {C : Type u} [SmallCategory C] (G : (Cᵒᵖ ⥤ Type u) ⥤ Type u) :
    IsPresheafCategory.{u} (PresheafGrothendieck (G ⋙ discreteCatFunctor)) ↔
      IsFamiliallyRepresentable G := by
 let hT : aU ((ai Cᵒᵖ).obj PUnit) := bY (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
  (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
 obtain ⟨a, _, _⟩ := mathoverflow_414012_idempotentComplete (G ⋙ cv) (fun X => f7 (G.obj X))
 exact a.trans (f8 hT G).symm

/-! ## Section 4. Arbitrary bases, non-presheaf fibers, and discrete fibrations -/
private noncomputable def f9 {z : Type u₁} [Category.{u} z]
 {p : Type u₂} [Category.{u} p] {D : z ⥤ Cat.{u, u}} (c : z ≌ p)
 (P : cl D) : cl (c.2 ⋙ D) :=
 let e {X : p} {i : P.Idx} (g : P.arity.obj i ⟶ c.2.obj X) :
  a4 P.arity (c.2.obj X) := a5 g
 let hnat {X Y : p} (f : X ⟶ Y) (a : a4 (P.arity ⋙ c.1) X) :
  (c.3.hom.app (P.arity.obj a.1) ≫ c.2.map a.hom) ≫ c.2.map f =
   c.3.hom.app (P.arity.obj a.1) ≫ c.2.map (a.hom ≫ f) :=
  (aw _ _ _).trans (bq (_ ≫ ·) (c.2.map_comp a.hom f).symm)
 let d (X : p) : a4 (P.arity ⋙ c.1) X ≌
  a4 P.arity (c.2.obj X) :=
  { functor :=
     { obj := fun a => e (c.3.hom.app (P.arity.obj a.1) ≫ c.2.map a.hom)
       map := fun {a₁ a₂} m => a6 m.1 (by
        have t : P.arity.map m.1 ≫ c.3.hom.app (P.arity.obj a₂.1) = c.3.hom.app (P.arity.obj a₁.1) ≫
          c.2.map (c.1.map (P.arity.map m.1)) :=
         c.3.hom.naturality (P.arity.map m.1)
        exact (aw _ _ _).symm.trans ((bq (· ≫ _) t).trans
         ((aw _ _ _).trans (bq (_ ≫ ·) ((c.2.map_comp _ _).symm.trans (bq c.2.map (aa m))))))) }
    inverse :=
     { obj := fun b => a5 (c.1.map b.hom ≫ c.4.hom.app X)
       map := fun m => a6 m.1 ((aw _ _ _).symm.trans (bq (· ≫ _) ((c.1.map_comp _ _).symm.trans
          (bq c.1.map (aa m))))) }
    unitIso := al (fun a => a7 (bF a.1) (by
      dsimp [e]
      have w : c.1.map (c.2.map a.hom) ≫ c.4.hom.app X =
       c.4.hom.app (c.1.obj (P.arity.obj a.1)) ≫ a.hom :=
       c.4.hom.naturality a.hom
      rw [P.arity.map_id, c.1.map_id, au, c.1.map_comp, aw, w, ← aw, c.functor_unitIso_comp, au]))
     (fun m => a9 _ _ ((av m.1).trans (au m.1).symm))
    counitIso := al (fun b => a7 (bF b.1) (by
      dsimp [e]; rw [P.arity.map_id, au, c.2.map_comp, ← aw]
      have s : c.3.hom.app (P.arity.obj b.1) ≫ c.2.map (c.1.map b.hom) =
       b.hom ≫ c.3.hom.app (c.2.obj X) :=
       (c.3.hom.naturality b.hom).symm
      rw [s, aw, c.unit_inverse_comp, av]))
     (fun m => a9 _ _ ((av m.1).trans (au m.1).symm)) }
 { Idx := P.Idx, arity := P.arity ⋙ c.1, equiv := fun X => (d X).trans (P.4 (c.2.obj X))
   mapIso := fun {X Y} f => al (fun a => (P.5 (c.2.map f)).app ((d X).1.obj a) ≪≫
     (P.4 (c.2.obj Y)).1.mapIso (bp (bq e (hnat f a))))
    (fun {a₁ a₂} m => by
     have o : (a8 (c.2.map f)).map ((d X).1.map m) ≫ eqToHom (bq e (hnat f a₂)) =
      eqToHom (bq e (hnat f a₁)) ≫ (d Y).1.map ((a8 f).map m) :=
      a9 _ _ (((bq (m.1 ≫ ·) ((du (bq e (hnat f a₂))).trans (bm _ _))).trans (av m.1)).trans
        ((bq (· ≫ m.1) ((du (bq e (hnat f a₁))).trans (bm _ _))).trans (au m.1)).symm)
     have hF := (((P.4 (c.2.obj Y)).1.map_comp _ _).symm.trans (bq (P.4 (c.2.obj Y)).1.map o)).trans
      ((P.4 (c.2.obj Y)).1.map_comp _ _)
     exact (aw _ _ _).symm.trans (((bq (· ≫ _) ((P.5 (c.2.map f)).hom.naturality
       ((d X).1.map m))).trans (aw _ _ _)).trans
       ((bq (_ ≫ ·) hF).trans (aw _ _ _).symm)))
   mapIso_id := fun X a => by
    have j : ∀ (g : c.2.obj X ⟶ c.2.obj X) (hg : g = 𝟙 _) (k : ((d X).1.obj a).hom ≫ g =
      ((d X).1.obj ((a8 (𝟙 X)).obj a)).hom),
     (P.5 g).hom.app ((d X).1.obj a) ≫ (P.4 (c.2.obj X)).1.map (eqToHom (bq e k)) =
     eqToHom (bq (fun r : D.obj (c.2.obj X) ⟶ _ => r.toFunctor.obj _)
      ((bq D.map hg).trans (zI D _))) ≫
      (P.4 (c.2.obj X)).1.map (eqToHom (bq (d X).1.obj (ab (f := a)).symm)) := by
     rintro _ rfl k
     refine ((bq (· ≫ _) (P.mapIso_id _ _)).trans (aw _ _ _)).trans
      (bq (_ ≫ ·) (((P.4 _).1.map_comp _ _).symm.trans (bq (P.4 _).1.map (bl _ _))))
    exact (j (c.2.map (𝟙 X)) (c.2.map_id X) (hnat (𝟙 X) a)).trans
     (bq (_ ≫ ·) (bq (P.4 (c.2.obj X)).1.map (bn (d X).1 _).symm))
   mapIso_comp := fun {X Y Z} f g a => by
    let q := eqToHom (bq e (hnat f a)); let x := eqToHom (bq e (hnat g ((a8 f).obj a)))
    have l : (a8 g).obj ((a8 f).obj a) = (a8 (f ≫ g)).obj a := CostructuredArrow.map_comp.symm
    let y := eqToHom (bq (d Z).1.obj l)
    have j : ∀ (h : c.2.obj X ⟶ c.2.obj Z) (A : h = c.2.map f ≫ c.2.map g)
     (k : ((d X).1.obj a).hom ≫ h = ((d Z).1.obj ((a8 (f ≫ g)).obj a)).hom),
     (P.5 h).hom.app ((d X).1.obj a) ≫ (P.4 (c.2.obj Z)).1.map (eqToHom (bq e k)) =
     eqToHom (bq (fun r : D.obj (c.2.obj X) ⟶ D.obj (c.2.obj Z) =>
      r.toFunctor.obj (((P.4 (c.2.obj X)).1.obj ((d X).1.obj a))))
      ((bq D.map A).trans (zC D _ _))) ≫
      (tF (D.map (c.2.map g))).map ((P.5 (c.2.map f)).hom.app ((d X).1.obj a) ≫
        (P.4 (c.2.obj Y)).1.map q) ≫
      ((P.5 (c.2.map g)).hom.app ((d Y).1.obj ((a8 f).obj a)) ≫ (P.4 (c.2.obj Z)).1.map x) ≫
      (P.4 (c.2.obj Z)).1.map y := by
     rintro _ rfl k; have t := (P.5 (c.2.map g)).hom.naturality q
     have n : (P.4 (c.2.obj Z)).1.map ((a8 (c.2.map g)).map q) ≫ (P.4 (c.2.obj Z)).1.map x ≫
      (P.4 (c.2.obj Z)).1.map y =
      (P.4 (c.2.obj Z)).1.map (eqToHom CostructuredArrow.map_comp.symm ≫ eqToHom (bq e k)) := by
      simp only [← (P.4 (c.2.obj Z)).1.map_comp]
      exact bq (P.4 (c.2.obj Z)).1.map (by simp only [q, x, y, bn, bl])
     refine ((bq (· ≫ _) (P.mapIso_comp _ _ _)).trans (aw _ _ _)).trans (bq (_ ≫ ·) ?_)
     refine Eq.trans ?_ (bq (· ≫ _) ((tF (D.map (c.2.map g))).map_comp _ _)).symm; simp only [aw]
     refine bq (_ ≫ ·) ?_
     refine (bq (_ ≫ ·) (((P.4 (c.2.obj Z)).1.map_comp _ _).symm.trans n.symm)).trans ?_
     exact (aw _ _ _).symm.trans ((bq (· ≫ _) t.symm).trans (aw _ _ _))
    exact (j (c.2.map (f ≫ g)) (c.2.map_comp f g) (hnat (f ≫ g) a)).trans
     (bq (_ ≫ ·) (bq (_ ≫ ·) (bq (_ ≫ ·) (bq (P.4 (c.2.obj Z)).1.map (bn (d Z).1 l).symm)))) }

/-- Arbitrary locally `u`-small `u`-cocomplete bases. -/
theorem presheafGrothendieck_arbitrary_base_iff {B : Type u₁} [Category.{u} B]
    [HasColimitsOfSize.{u, u} B] (D : B ⥤ Cat.{u, u}) :
    (IsPresheafCategory.{u} (PresheafGrothendieck D) ↔
      IsPresheafCategory.{u} B ∧
        Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor))) ∧
    (IsPresheafCategory.{u} B →
      (Nonempty (DisplayedFamilialPresentation (D ⋙ karoubiCatFunctor)) ↔
        IsPraStreetFibration (D ⋙ karoubiCatFunctor)) ∧
      (IsPraStreetFibration (D ⋙ karoubiCatFunctor) ↔
        HasSmallGenericGenerator (D ⋙ karoubiCatFunctor))) := by
 have k : IsPresheafCategory.{u} B → ∃ T : B, bD (IsTerminal T) := by
  rintro ⟨C, _, ⟨q⟩⟩; let r : Cᵒᵖ ⥤ Type u := (ai Cᵒᵖ).obj PUnit
  have o : IsTerminal r := IsTerminal.ofUniqueHom (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
   (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
  exact ⟨q.2.obj r, ⟨IsTerminal.ofUniqueHom
   (fun X => (q.toAdjunction.homEquiv X r) (o.from (q.1.obj X)))
   (fun X _ => (q.toAdjunction.homEquiv X r).symm.injective (o.hom_ext _ _))⟩⟩
 refine ⟨⟨fun h => ?_, ?_⟩, fun y => ?_⟩
 · obtain ⟨y, n⟩ := eu D h; exact ⟨y, et n⟩
 · rintro ⟨⟨C, _, ⟨c⟩⟩, ⟨P⟩⟩; let D' := D ⋙ ch
   let E : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} := c.2 ⋙ D'; let A : cl E := f9 c P
   obtain ⟨t, _⟩ := presheafGrothendieck_karoubi_fibredEquivalence D; obtain ⟨s, _⟩ := eo A
   obtain ⟨w, _⟩ := collage_presheaf_fibredEquivalence C A.arity
   let a : cc E ⥤ cc D' :=
    { obj := fun S => ⟨c.2.obj S.1, S.2⟩, map := fun F => ⟨c.2.map F.1, F.2⟩
      map_id := fun S => dl (c.2.map_id S.1) fun d x => by
       let S' : cc D' := ⟨c.2.obj S.1, S.2⟩; refine (bq (S.2.map _ ·) (dn S d x)).trans ?_
       exact ((c8 S.2 _ _ x).symm.trans (bq (S.2.map · x) (op_comp.symm.trans
         (bq aM (bl _ _))))).trans (dn S' d x).symm
      map_comp := fun {m i p} ψ1 e =>
       dl (c.2.map_comp ψ1.1 e.1) fun d x => by
        let S1' : cc D' := ⟨c.2.obj m.1, m.2⟩; let S2' : cc D' := ⟨c.2.obj i.1, i.2⟩
        let S3' : cc D' := ⟨c.2.obj p.1, p.2⟩; refine (bq (p.2.map _ ·) (dp ψ1 e d x)).trans ?_
        exact ((c8 p.2 _ _ _).symm.trans (bq (p.2.map · _) (op_comp.symm.trans
          (bq aM (bl _ _))))).trans
         (dp (⟨c.2.map ψ1.1, ψ1.2⟩ : S1' ⟶ S2') (⟨c.2.map e.1, e.2⟩ : S2' ⟶ S3') d x).symm }
   have _ : a.Faithful := ⟨fun {m i} {ψ1 e} h => by
    have hb : ψ1.1 = e.1 := c.2.map_injective (bq cb h); refine dl hb fun d x => ?_
    have G := dm h d x; rcases ψ1 with ⟨b₁, f1⟩; rcases e with ⟨b₂, f2⟩
    dsimp [a] at hb G ⊢; subst hb
    simpa only [bm, op_id, i.2.map_id, types_id_apply] using G⟩
   have _ : a.Full := ⟨fun {m i} φ => by
    let j := bX c.2; let g : m.1 ⟶ i.1 := j.preimage φ.1
    have hg : c.2.map g = φ.1 := j.map_preimage φ.1
    exact ⟨⟨g, φ.2 ≫ eqToHom (bq (fun b => (tF (D'.map b)).op ⋙ i.2) hg.symm)⟩, dl hg fun d x => by
      have l : ∀ (b : _) (hb : c.2.map g = b) (z : m.2 ⟶ (tF (D'.map b)).op ⋙ i.2),
       i.2.map (eqToHom (bq (fun u => tO (D'.map u) d) hb.symm)).op
        ((eqToHom (bq (fun u => (tF (D'.map u)).op ⋙ i.2) hb.symm)).app
         (op d) (z.app (op d) x)) = z.app (op d) x := by
       rintro _ rfl z; simp only [bm, NatTrans.id_app, op_id, i.2.map_id, types_id_apply]
      exact l φ.1 hg φ.2⟩⟩
   have _ : a.EssSurj := ⟨fun R =>
    ⟨⟨c.1.obj R.1, (tF (D'.map (c.3.inv.app R.1))).op ⋙ R.2⟩, ⟨dt (c.3.app R.1).symm (bF _)⟩⟩⟩
   have _ : a.IsEquivalence := {}
   exact ⟨cf C A.arity, bj, ⟨t.trans (a.asEquivalence.symm.trans (s.symm.trans w))⟩⟩
 · obtain ⟨T, ⟨hT⟩⟩ := k y
   exact ⟨⟨fun ⟨P⟩ => eF hT P, fun h => et (eG h)⟩, ⟨eG, fun h => let ⟨P⟩ := et h;
      eF hT P⟩⟩

/-- A cloven contravariant indexed category (pseudofunctor) over a base category `B` with
locally `u`-small fibers,. -/
structure ClovenIndexedCategory (B : Type u₁) [Category.{u} B] :
    Type (max u₁ (u₂ + 1) (u + 1)) where
  Fiber : B → Type u₂
  [instCategoryFiber : ∀ X : B, Category.{u} (Fiber X)]
  pullback : ∀ ⦃X Y : B⦄, (X ⟶ Y) → (Fiber Y ⥤ Fiber X)
  pullbackId : ∀ X : B, 𝟭 (Fiber X) ≅ pullback (𝟙 X)
  pullbackComp : ∀ ⦃X Y Z : B⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback g ⋙ pullback f ≅ pullback (f ≫ g)
  left_unitality : ∀ ⦃X Y : B⦄ (f : X ⟶ Y) (M : Fiber Y),
    (pullbackId X).hom.app ((pullback f).obj M) ≫ (pullbackComp (𝟙 X) f).hom.app M =
      eqToHom (congrArg (fun g : X ⟶ Y ↦ (pullback g).obj M) (Category.id_comp f).symm)
  right_unitality : ∀ ⦃X Y : B⦄ (f : X ⟶ Y) (M : Fiber Y),
    (pullback f).map ((pullbackId Y).hom.app M) ≫ (pullbackComp f (𝟙 Y)).hom.app M =
      eqToHom (congrArg (fun g : X ⟶ Y ↦ (pullback g).obj M) (Category.comp_id f).symm)
  associativity : ∀ ⦃W X Y Z : B⦄ (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (M : Fiber Z),
    (pullback f).map ((pullbackComp g h).hom.app M) ≫ (pullbackComp f (g ≫ h)).hom.app M =
      (pullbackComp f g).hom.app ((pullback h).obj M) ≫
        (pullbackComp (f ≫ g) h).hom.app M ≫
        eqToHom (congrArg (fun k : W ⟶ Z ↦ (pullback k).obj M) (Category.assoc f g h))

/-- The category instance on each fiber `F.Fiber X` of a cloven indexed category `F`. -/
instance instCategoryClovenFiber {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) (X : B) : Category.{u} (F.Fiber X) :=
  F.instCategoryFiber X

/-- The contravariant Grothendieck construction (total category) of a cloven indexed category
`F` over `B`, whose objects are pairs `(base, fiber)` with `fiber : F.Fiber base`. -/
structure IndexedGrothendieck {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : Type (max u₁ u₂) where
  base : B
  fiber : F.Fiber base

/-- A morphism `(X, M) ⟶ (Y, N)` in `IndexedGrothendieck F`: a base morphism `f : X ⟶ Y`. -/
structure IndexedGrothendieck.Hom {B : Type u₁} [Category.{u} B]
    {F : ClovenIndexedCategory.{u, u₁, u₂} B} (P Q : IndexedGrothendieck F) : Type u where
  base : P.base ⟶ Q.base
  fiber : P.fiber ⟶ (F.pullback base).obj Q.fiber
private lemma fa {B : Type u₁} [Category.{u} B]
 {F : ClovenIndexedCategory.{u, u₁, u₂} B} {P Q : IndexedGrothendieck F}
 {b a : IndexedGrothendieck.Hom P Q} (hb : b.1 = a.1)
 (hf : b.2 ≫ eqToHom (bq (fun g : P.1 ⟶ Q.1 => (F.pullback g).obj Q.2) hb) = a.2) : b = a :=
 by
 rcases b with ⟨b₁, c⟩; rcases a with ⟨b₂, f2⟩; dsimp at hb hf; subst hb
 exact bq (IndexedGrothendieck.Hom.mk b₁) ((av c).symm.trans ((bq (c ≫ ·) (bm _ _)).symm.trans hf))
private lemma fd {B : Type u₁} [Category.{u} B]
 {F : ClovenIndexedCategory.{u, u₁, u₂} B} {P Q : IndexedGrothendieck F}
 {b a : IndexedGrothendieck.Hom P Q} (h : b = a) :
 b.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2)
  (bq IndexedGrothendieck.Hom.base h)) = a.2 := by
 cases h; simp only [bm, av]

/-- Category structure on `IndexedGrothendieck F`. -/
instance instCategoryIndexedGrothendieck {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) :
    Category.{u} (IndexedGrothendieck F) where
  Hom := IndexedGrothendieck.Hom
  id P := ⟨𝟙 P.base, (F.pullbackId P.base).hom.app P.fiber⟩
  comp φ ψ := ⟨φ.base ≫ ψ.base,
    φ.fiber ≫ (F.pullback φ.base).map ψ.fiber ≫ (F.pullbackComp φ.base ψ.base).hom.app _⟩
  id_comp {P Q} φ := (fun {a b : P.base ⟶ Q.base} {u : P.fiber ⟶ (F.pullback a).obj Q.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Q.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k) (Category.id_comp φ.base)
    (((Category.assoc _ _ _).trans
      (congrArg ((F.pullbackId P.base).hom.app P.fiber ≫ ·) (Category.assoc _ _ _))).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((F.pullbackId P.base).hom.naturality φ.fiber).symm)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (φ.fiber ≫ ·)
            (((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (F.left_unitality φ.base Q.fiber))).trans
              ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans
            (Category.comp_id φ.fiber)))))
  comp_id {P Q} φ := (fun {a b : P.base ⟶ Q.base} {u : P.fiber ⟶ (F.pullback a).obj Q.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Q.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Q.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k) (Category.comp_id φ.base)
    (((Category.assoc _ _ _).trans
      (congrArg (φ.fiber ≫ ·)
        (((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (F.right_unitality φ.base Q.fiber)))).trans
          ((eqToHom_trans _ _).trans (eqToHom_refl _ _))))).trans
      (Category.comp_id φ.fiber))
  assoc {P _ Y Z} φ ψ θ := (fun {a b : P.base ⟶ Z.base} {u : P.fiber ⟶ (F.pullback a).obj Z.fiber}
        {v : P.fiber ⟶ (F.pullback b).obj Z.fiber} (e : a = b)
        (k : u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Z.fiber) e) = v) ↦
      e.rec (motive := fun c d ↦ ∀ w,
          u ≫ eqToHom (congrArg (fun x ↦ (F.pullback x).obj Z.fiber) d) = w →
          IndexedGrothendieck.Hom.mk a u = ⟨c, w⟩)
        (fun _ k' ↦ congrArg (IndexedGrothendieck.Hom.mk a)
          ((Category.comp_id u).symm.trans k')) v k)
    (Category.assoc φ.base ψ.base θ.base)
    (let a1 := (F.pullbackComp φ.base ψ.base).hom.app ((F.pullback θ.base).obj Z.fiber)
     let a2 := (F.pullbackComp (φ.base ≫ ψ.base) θ.base).hom.app Z.fiber
     let b1 := (F.pullback φ.base).map ((F.pullbackComp ψ.base θ.base).hom.app Z.fiber)
     let b2 := (F.pullbackComp φ.base (ψ.base ≫ θ.base)).hom.app Z.fiber
     let e0 := eqToHom (congrArg (fun k ↦ (F.pullback k).obj Z.fiber)
       (Category.assoc φ.base ψ.base θ.base))
     let a1' := (F.pullbackComp φ.base ψ.base).hom.app Y.fiber
     let pψ := (F.pullback φ.base).map ψ.fiber
     let pθ := (F.pullback φ.base).map ((F.pullback ψ.base).map θ.fiber)
     let qθ := (F.pullback (φ.base ≫ ψ.base)).map θ.fiber
     have hcoh : b1 ≫ b2 = a1 ≫ a2 ≫ e0 := F.associativity φ.base ψ.base θ.base Z.fiber
     have hnat : pθ ≫ a1 ≫ a2 ≫ e0 = a1' ≫ qθ ≫ a2 ≫ e0 :=
       (Category.assoc pθ a1 (a2 ≫ e0)).symm.trans
         ((congrArg (· ≫ (a2 ≫ e0)) ((F.pullbackComp φ.base ψ.base).hom.naturality θ.fiber)).trans
           (Category.assoc a1' qθ (a2 ≫ e0)))
     have hmid : (F.pullback φ.base).map (ψ.fiber ≫ (F.pullback ψ.base).map θ.fiber ≫
           (F.pullbackComp ψ.base θ.base).hom.app Z.fiber) ≫ b2 = pψ ≫ a1' ≫ qθ ≫ a2 ≫ e0 :=
       ((congrArg (· ≫ b2) ((F.pullback φ.base).map_comp ψ.fiber _)).trans
         (Category.assoc pψ _ b2)).trans (congrArg (pψ ≫ ·)
           (((congrArg (· ≫ b2) ((F.pullback φ.base).map_comp _ _)).trans
             (Category.assoc pθ b1 b2)).trans ((congrArg (pθ ≫ ·) hcoh).trans hnat)))
     (Category.assoc (φ.fiber ≫ pψ ≫ a1') (qθ ≫ a2) e0).trans
       ((Category.assoc φ.fiber (pψ ≫ a1') ((qθ ≫ a2) ≫ e0)).trans
         (congrArg (φ.fiber ≫ ·) ((Category.assoc pψ a1' ((qθ ≫ a2) ≫ e0)).trans
           ((congrArg (pψ ≫ ·) (congrArg (a1' ≫ ·) (Category.assoc qθ a2 e0))).trans
             hmid.symm)))))

/-- The canonical projection functor `IndexedGrothendieck F ⥤ B`. -/
def IndexedGrothendieck.proj {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : IndexedGrothendieck F ⥤ B where
  obj P := P.base
  map φ := φ.base

/-- An object `Z` of a category `A` is a strict initial object. -/
def IsStrictInitialObj {A : Type u₁} [Category.{v₁} A] (Z : A) : Prop :=
  Nonempty (IsInitial Z) ∧ ∀ ⦃X : A⦄ (f : X ⟶ Z), IsIso f

/-- A cloven indexed category `F` over `B` is an essential `u`-cocomplete strict-initial
bifibration. -/
def IsEssentialStrictInitialBifibration {B : Type u₁} [Category.{u} B]
    (F : ClovenIndexedCategory.{u, u₁, u₂} B) : Prop :=
  (∀ X : B, HasColimitsOfSize.{u, u} (F.Fiber X)) ∧
  (∀ X : B, ∃ Z : F.Fiber X, IsStrictInitialObj Z) ∧
  (∀ ⦃X Y : B⦄ (f : X ⟶ Y),
    (F.pullback f).IsRightAdjoint ∧ PreservesColimitsOfSize.{u, u} (F.pullback f))

private abbrev cB := @IndexedGrothendieck.proj
private abbrev cC := @IndexedGrothendieck.Hom.base
private abbrev cD := @IndexedGrothendieck
private def fe {E : Type u₁} [Category.{u} E] {K : Type u} [ar K]
 (A : K ⥤ E) : E ⥤ (Kᵒᵖ ⥤ Type u) where
 obj X := { obj := fun k => A.obj k.unop ⟶ X, map := fun m => am fun g => A.map m.unop ≫ g }
 map f := { app := fun _ => am fun g => g ≫ f }
private def fg {B : Type u₁} [Category.{u} B]
 {F : ClovenIndexedCategory.{u, u₁, u₂} B} {I : Type u} [ar I]
 (S : I ⥤ cD F) (P : cD F) :
 (a4 (S ⋙ cB F) P.1)ᵒᵖ ⥤ Type u where
 obj a := { b : S.obj a.unop.1 ⟶ P // b.1 = a.unop.hom }
 map m := am fun q =>
  ⟨S.map m.unop.1 ≫ q.1, (bq ((S.map m.unop.1).1 ≫ ·) q.2).trans (aa m.unop)⟩
 map_id a := cN.{u} (fun q => bt ((bq (· ≫ q.1) (zI S a.unop.1)).trans (au q.1)))
 map_comp m₁ m₂ := cN.{u} (fun q => bt ((bq (· ≫ q.1) (zC S m₂.unop.1 m₁.unop.1)).trans (aw _ _ _)))
private def fh {B : Type u₁} [Category.{u} B]
 (F : ClovenIndexedCategory.{u, u₁, u₂} B) {I : Type u} [ar I]
 (S : I ⥤ cD F) :
 cD F ⥤ cc (cg (S ⋙ cB F)) where
 obj P := ⟨P.1, fg S P⟩
 map θ :=
  { base := θ.1
    fiber :=
     { app := fun _ => am fun q => ⟨q.1 ≫ θ, bq (· ≫ θ.1) q.2⟩
       naturality := fun {_ _} _ =>
        cN.{u} (fun _ => bt (aw _ _ _)) } }
 map_id P := dl rfl fun a q => by
  let D₀ := cg (S ⋙ cB F); let P' : cc D₀ := ⟨P.1, fg S P⟩; refine Eq.trans ?_ (dn P' a q).symm
  refine bt ?_
  have c : (eqToHom (bq (fun b : D₀.obj P.1 ⟶ D₀.obj P.1 =>
   b.toFunctor.obj a) (zI D₀ P.1))).1 =
   𝟙 a.1 := (du _).trans (bm _ _)
  exact ((bq (· ≫ (q.1 ≫ 𝟙 P)) (zI S a.1)).trans ((au _).trans (av q.1))).trans
   ((bq (fun u => S.map u ≫ q.1) c).trans ((bq (· ≫ q.1) (zI S a.1)).trans (au q.1))).symm
 map_comp {P₁ P₂ P₃} θ1 θ2 := dl rfl fun a q => by
  let D₀ := cg (S ⋙ cB F)
  let e : (⟨P₁.1, fg S P₁⟩ : cc D₀) ⟶ ⟨P₂.1, fg S P₂⟩ := ⟨θ1.1,
    { app := fun _ => am fun r => ⟨r.1 ≫ θ1, bq (· ≫ θ1.1) r.2⟩
      naturality := fun {_ _} _ =>
       cN.{u} (fun _ => bt (aw _ _ _)) }⟩
  let d : (⟨P₂.1, fg S P₂⟩ : cc D₀) ⟶ ⟨P₃.1, fg S P₃⟩ := ⟨θ2.1,
    { app := fun _ => am fun r => ⟨r.1 ≫ θ2, bq (· ≫ θ2.1) r.2⟩
      naturality := fun {_ _} _ =>
       cN.{u} (fun _ => bt (aw _ _ _)) }⟩
  refine Eq.trans ?_ (dp e d a q).symm; refine bt ?_
  have c : (eqToHom (bq (fun b : D₀.obj P₁.1 ⟶ D₀.obj P₃.1 =>
   b.toFunctor.obj a) (zC D₀ θ1.1 θ2.1))).1 = 𝟙 a.1 :=
   (du _).trans (bm _ _)
  exact ((bq (· ≫ (q.1 ≫ θ1 ≫ θ2)) (zI S a.1)).trans (au _)).trans
   ((bq (fun u => S.map u ≫ (q.1 ≫ θ1) ≫ θ2) c).trans ((bq (· ≫ _) (zI S a.1)).trans
     ((au _).trans (aw q.1 θ1 θ2)))).symm
private lemma fi {B : Type u₁} [Category.{u} B]
 {F : ClovenIndexedCategory.{u, u₁, u₂} B} (Z : ∀ X : B, F.Fiber X)
 (a : ∀ X, aV (Z X))
 (b : ∀ (X : B) {M : F.Fiber X} (u : M ⟶ Z X), IsIso u)
 (d : ∀ {X Y : B} (f : X ⟶ Y), aV ((F.pullback f).obj (Z Y)))
 {P : cD F} {Y : B} (g : ¬ bD (aV P.2))
 (e : P ⟶ ⟨Y, Z Y⟩) : False := by
 let c : (F.pullback e.1).obj (Z Y) ≅ Z P.1 := (d e.1).uniqueUpToIso (a _)
 have _ : IsIso (e.2 ≫ c.hom) := b P.1 _
 exact g ⟨IsInitial.ofIso (a P.1) (asIso (e.2 ≫ c.hom)).symm⟩
private lemma fj {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory.{u, u₁, u₂} B}
 (Z : ∀ X : B, F.Fiber X) (d : ∀ X, IsInitial (Z X))
 (p : ∀ (X : B) {M : F.Fiber X} (u : M ⟶ Z X), IsIso u)
 (H : ∀ {X Y : B} (f : X ⟶ Y), IsInitial ((F.pullback f).obj (Z Y)))
 (n : cD F) (z : IsTiny.{u} n)
 (A : ¬ bD (IsInitial n.2)) {W Y : B} (g : W ⟶ Y)
 {L : F.Fiber W ⥤ F.Fiber Y} (i : L ⊣ F.pullback g) (M : F.Fiber W) :
 bE (fun (l : n ⟶ ⟨W, M⟩) =>
  (⟨l.1 ≫ g, l.2 ≫ (F.pullback l.1).map (i.unit.app M) ≫
   (F.pullbackComp l.1 g).hom.app (L.obj M)⟩ : n ⟶ ⟨Y, L.obj M⟩)) := by
 have e : ∀ {P : cD F} {Y' : B}, ¬ bD (IsInitial P.2) → (P ⟶ ⟨Y', Z Y'⟩) → False :=
  fun V l => fi Z d p H V l
 let _ : ar dX.{u} := dY; let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op (n))) := z
 let R : dX.{u} ⥤ cD F :=
  { obj := fun
     | .zero => ⟨W, Z W⟩
     | .left => ⟨Y, Z Y⟩
     | .right => ⟨W, M⟩
    map := fun {a b} m =>
     match a, b, m with
     | .zero, .zero, _ => 𝟙 (⟨W, Z W⟩ : cD F)
     | .left, .left, _ => 𝟙 (⟨Y, Z Y⟩ : cD F)
     | .right, .right, _ => 𝟙 (⟨W, M⟩ : cD F)
     | .zero, .left, _ => ⟨g, (d W).to _⟩
     | .zero, .right, _ => ⟨𝟙 W, (d W).to _⟩
     | .left, .zero, m => nomatch m
     | .left, .right, m => nomatch m
     | .right, .zero, m => nomatch m
     | .right, .left, m => nomatch m
    map_id := fun a => by cases a <;> rfl
    map_comp := fun {a b c} m₁ m₂ => by
     cases a <;> cases b <;> cases c <;> cases m₁ <;> cases m₂
     · exact (au (𝟙 (⟨W, Z W⟩ : cD F))).symm
     · exact fa (au g).symm ((d W).hom_ext _ _)
     · exact fa (au (𝟙 W)).symm ((d W).hom_ext _ _)
     · exact fa (av g).symm ((d W).hom_ext _ _)
     · exact fa (av (𝟙 W)).symm ((d W).hom_ext _ _)
     · exact (au (𝟙 (⟨Y, Z Y⟩ : cD F))).symm
     · exact (au (𝟙 (⟨W, M⟩ : cD F))).symm }
 let x : (⟨W, M⟩ : cD F) ⟶ ⟨Y, L.obj M⟩ := ⟨g, i.unit.app M⟩
 let t : Cocone R :=
  { pt := ⟨Y, L.obj M⟩
    ι :=
     { app := fun
        | .zero => ⟨g, (d W).to _⟩
        | .left => ⟨𝟙 Y, (d Y).to _⟩
        | .right => x
       naturality := fun {a b} m => by
        cases a <;> cases b <;> cases m
        · exact (au _).trans (av _).symm
        · exact fa ((av g).trans (av g).symm) ((d W).hom_ext _ _)
        · exact fa ((au g).trans (av g).symm) ((d W).hom_ext _ _)
        · exact (au _).trans (av _).symm
        · exact (au _).trans (av _).symm } }
 have K : IsColimit t :=
  { desc := fun s =>
     let r : Y ⟶ s.pt.1 := (s.ι.app .left).1
     have D : g ≫ r = (s.ι.app .right).1 := by
      have N := bq cC (s.w (dX.Hom.inl : dX.zero ⟶ .left))
      have G := bq cC (s.w (dX.Hom.inr : dX.zero ⟶ .right)); exact N.trans (G.symm.trans (au _))
     ⟨r, (i.homEquiv M ((F.pullback r).obj s.pt.2)).symm ((s.ι.app .right).2 ≫
       eqToHom (bq (fun k => (F.pullback k).obj s.pt.2) D.symm) ≫
       (F.pullbackComp g r).inv.app s.pt.2)⟩
    fac := fun s j => by
     cases j
     · exact fa (show g ≫ (s.ι.app .left).1 = (s.ι.app .zero).1 from bq cC
         (s.w (dX.Hom.inl : dX.zero ⟶ dX.left))) ((d W).hom_ext _ _)
     · exact fa (au _) ((d Y).hom_ext _ _)
     · have D : g ≫ (s.ι.app .left).1 = (s.ι.app .right).1 := by
        have N := bq cC (s.w (dX.Hom.inl : dX.zero ⟶ .left))
        have G := bq cC (s.w (dX.Hom.inr : dX.zero ⟶ .right)); exact N.trans (G.symm.trans (au _))
       refine fa D ?_
       change (i.unit.app M ≫ (F.pullback g).map ((i.homEquiv M _).symm _) ≫
        (F.pullbackComp g (s.ι.app .left).1).hom.app s.pt.2) ≫ eqToHom _ = _
       simp only [aw]
       have a1 : ∀ u : L.obj M ⟶ (F.pullback (s.ι.app .left).1).obj s.pt.2,
        i.unit.app M ≫ (F.pullback g).map u = i.homEquiv M _ u :=
        fun u => (i.homEquiv_unit M _ u).symm
       rw [← aw (i.unit.app M), a1, aH]; simp only [aw, Iso.inv_hom_id_app_assoc, bl, bm, av]
    uniq := fun s m hm => by
     have C : m.1 = (s.ι.app .left).1 := (au m.1).symm.trans (bq cC (hm .left)); refine fa C ?_
     rcases m with ⟨mb, S⟩; dsimp at C hm ⊢; subst C; let r := (s.ι.app .left).1
     rw [bm, av]; apply (i.homEquiv M ((F.pullback r).obj s.pt.2)).injective; rw [aH, bU]
     have J := hm .right; have y : g ≫ r = (s.ι.app .right).1 := bq cC J
     have U : i.unit.app M ≫ (F.pullback g).map S ≫ (F.pullbackComp g r).hom.app s.pt.2 =
      (s.ι.app .right).2 ≫ eqToHom (bq (fun k => (F.pullback k).obj s.pt.2) y.symm) := by
      have : (t.ι.app .right ≫ (⟨r, S⟩ : t.pt ⟶ s.pt)).2 ≫
       eqToHom (bq (fun k => (F.pullback k).obj s.pt.2) y) =
       (s.ι.app .right).2 := fd J
      have N : (i.unit.app M ≫ (F.pullback g).map S ≫ (F.pullbackComp g r).hom.app s.pt.2) ≫
       eqToHom (bq (fun k => (F.pullback k).obj s.pt.2) y) =
       (s.ι.app .right).2 := this
      simpa only [aw, bl, bm, av] using
       bq (· ≫ eqToHom (bq (fun k => (F.pullback k).obj s.pt.2) y.symm)) N
     have G := bq (· ≫ (F.pullbackComp g r).inv.app s.pt.2) U; simp only [aw, bS] at G
     exact (bq (i.unit.app M ≫ ·) (av _)).symm.trans G }
 let q := isColimitOfPreserves (coyoneda.obj (op (n))) K
 have Q : IsEmpty (n ⟶ R.obj .zero) := ⟨e A⟩; have hL : IsEmpty (n ⟶ R.obj .left) := ⟨e A⟩
 let h : Cocone (R ⋙ coyoneda.obj (op (n))) :=
  { pt := n ⟶ ⟨W, M⟩
    ι :=
     { app := fun
        | .zero => am fun l => bC (Q.false l)
        | .left => am fun l => bC (hL.false l)
        | .right => 𝟙 _
       naturality := fun {a b} m => by
        cases a <;> cases b <;> cases m
        · rfl
        · exact cN.{u} (fun l => bC (Q.false l))
        · exact cN.{u} (fun l => bC (Q.false l))
        · rfl
        · exact cN.{u} (fun l => av l) } }
 let o : (n ⟶ ⟨Y, L.obj M⟩) → (n ⟶ ⟨W, M⟩) := q.desc h
 have a0 : ∀ l : n ⟶ ⟨W, M⟩, o (l ≫ x) = l := ac (q.fac h .right)
 have T : ∀ ψ : n ⟶ ⟨Y, L.obj M⟩, o ψ ≫ x = ψ := by
  have a2 : h.ι.app .right ≫ ((coyoneda.obj (op (n))).mapCocone t).ι.app .right =
   ((coyoneda.obj (op (n))).mapCocone t).ι.app .right := au _
  have E : q.desc h ≫ (coyoneda.obj (op (n))).map x = 𝟙 _ := q.hom_ext fun j => by
    cases j
    · exact cN.{u} (fun l => bC (Q.false l))
    · exact cN.{u} (fun l => bC (hL.false l))
    · rw [← aw, q.fac h .right, au]; exact (av _).symm
  exact ac E
 exact ⟨(Function.LeftInverse.injective a0), (Function.RightInverse.surjective T)⟩
private lemma fk {C : Type u₁} [Category.{v₁} C] {P : C ⥤ Cat.{u, u}} {X Y : cc P} {b : X.1 ⟶ Y.1}
 {c a : X.2 ⟶ (tF (P.map b)).op ⋙ Y.2}
 (h : (⟨b, c⟩ : X ⟶ Y) = ⟨b, a⟩) : c = a := by
 cases h; rfl
private lemma fl {C : Type u} [ar C] {F : ClovenIndexedCategory.{u, u + 1, u₂} (Cᵒᵖ ⥤ Type u)}
 (Z : ∀ X : Cᵒᵖ ⥤ Type u, F.Fiber X) (i : ∀ X, IsInitial (Z X))
 (T : ∀ (X : Cᵒᵖ ⥤ Type u) {M : F.Fiber X} (u : M ⟶ Z X), IsIso u)
 (e3 : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), IsInitial ((F.pullback f).obj (Z Y)))
 (A : cD F) (a2 : IsTiny.{u} A)
 (f0 : ¬ bD (IsInitial A.2)) {X : Cᵒᵖ ⥤ Type u}
 (f : A.1 ⟶ X) (c3 : PreservesColimitsOfSize.{u, u} (F.pullback f))
 {L : F.Fiber A.1 ⥤ F.Fiber X} (a3 : L ⊣ F.pullback f)
 (a1 : ∀ Y : Cᵒᵖ ⥤ Type u, HasColimitsOfSize.{u, u} (F.Fiber Y)) :
 IsTiny.{u} (L.obj A.2) := by
 have _ : ∀ Y, HasColimitsOfSize.{u, u} (F.Fiber Y) := a1
 have D : ∀ {P : cD F} {Y' : Cᵒᵖ ⥤ Type u}, ¬ bD (IsInitial P.2) → (P ⟶ ⟨Y', Z Y'⟩) → False :=
  fun f1 φ => fi Z i T e3 f1 φ
 refine ⟨fun {J _} => ⟨fun {M} => ⟨fun {s} hs => ⟨?_⟩⟩⟩⟩
 let _ : PreservesColimitsOfSize.{u, u} (coyoneda.obj (op (A))) := a2
 let _ : PreservesColimitsOfSize.{u, u} (F.pullback f) := c3
 let Dw : WithInitial J ⥤ cD F :=
  { obj := fun
     | .star => ⟨X, Z X⟩
     | .of j => ⟨X, M.obj j⟩
    map := fun {a b} m =>
     match a, b, m with
     | .star, .star, _ => 𝟙 (⟨X, Z X⟩ : cD F)
     | .star, .of j, _ => ⟨𝟙 X, (i X).to _⟩
     | .of _, .star, m => bA m
     | .of j₁, .of B, m => ⟨𝟙 X, M.map (WithInitial.incl.preimage m) ≫ (F.pullbackId X).hom.app _⟩
    map_id := fun a => by
     rcases a with j | _
     · refine fa rfl ?_
       have hm : WithInitial.incl.preimage (𝟙 (WithInitial.of j)) = 𝟙 j :=
        WithInitial.incl.map_injective
         ((WithInitial.incl.map_preimage _).trans (WithInitial.incl.map_id j).symm)
       change (M.map (WithInitial.incl.preimage (𝟙 (WithInitial.of j))) ≫
        (F.pullbackId X).hom.app _) ≫ eqToHom _ = (F.pullbackId X).hom.app _
       simp only [aw]; rw [hm, M.map_id, au, bm, av]
     · rfl
    map_comp := fun {a b c} m₁ m₂ => by
     rcases a with j₁ | _ <;> rcases b with B | _ <;> rcases c with j3 | _
     · refine fa (au (𝟙 X)).symm ?_
       have hm : WithInitial.incl.preimage (m₁ ≫ m₂) =
        WithInitial.incl.preimage m₁ ≫ WithInitial.incl.preimage m₂ :=
        WithInitial.incl.map_injective ((WithInitial.incl.map_preimage _).trans
         (((WithInitial.incl.map_comp _ _).trans (bs (· ≫ ·) (WithInitial.incl.map_preimage m₁)
          (WithInitial.incl.map_preimage m₂))).symm))
       change (M.map (WithInitial.incl.preimage (m₁ ≫ m₂)) ≫ (F.pullbackId X).hom.app _) ≫
        eqToHom _ = (M.map (WithInitial.incl.preimage m₁) ≫ (F.pullbackId X).hom.app _) ≫
        (F.pullback (𝟙 X)).map (M.map (WithInitial.incl.preimage m₂) ≫
         (F.pullbackId X).hom.app _) ≫ (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app _
       rw [hm, M.map_comp, (F.pullback (𝟙 X)).map_comp]; simp only [aw]; refine bq (M.map _ ≫ ·) ?_
       have U : M.map (WithInitial.incl.preimage m₂) ≫ (F.pullbackId X).hom.app _ =
        (F.pullbackId X).hom.app _ ≫
         (F.pullback (𝟙 X)).map (M.map (WithInitial.incl.preimage m₂)) :=
        (F.pullbackId X).hom.naturality (M.map (WithInitial.incl.preimage m₂))
       rw [← aw ((F.pullbackId X).hom.app _), ← U, aw, F.right_unitality (𝟙 X)]
     · exact bA m₂
     · exact bA m₁
     · exact bA m₁
     · exact fa (au _).symm ((i X).hom_ext _ _)
     · exact bA m₂
     · exact fa (au _).symm ((i X).hom_ext _ _)
     · exact (au _).symm }
 let z : Cocone Dw :=
  { pt := ⟨X, s.pt⟩
    ι :=
     { app := fun
        | .star => ⟨𝟙 X, (i X).to _⟩
        | .of j => ⟨𝟙 X, s.ι.app j ≫ (F.pullbackId X).hom.app s.pt⟩
       naturality := fun {a b} m => by
        rcases a with j₁ | _ <;> rcases b with B | _
        · refine fa ((au _).trans (av _).symm) ?_
          change ((M.map (WithInitial.incl.preimage m) ≫ (F.pullbackId X).hom.app _) ≫
           (F.pullback (𝟙 X)).map (s.ι.app B ≫ (F.pullbackId X).hom.app s.pt) ≫
           (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app s.pt) ≫ eqToHom _ =
           (s.ι.app j₁ ≫ (F.pullbackId X).hom.app s.pt) ≫
            (F.pullback (𝟙 X)).map ((F.pullbackId X).hom.app s.pt) ≫
            (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app s.pt
          have c2 : (F.pullbackId X).hom.app s.pt ≫
           (F.pullback (𝟙 X)).map ((F.pullbackId X).hom.app s.pt) ≫
           (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app s.pt = (F.pullbackId X).hom.app s.pt := by
           have hu : (F.pullbackId X).hom.app s.pt ≫
            (F.pullbackId X).hom.app ((F.pullback (𝟙 X)).obj s.pt) =
            (F.pullbackId X).hom.app s.pt ≫
            (F.pullback (𝟙 X)).map ((F.pullbackId X).hom.app s.pt) :=
            (F.pullbackId X).hom.naturality ((F.pullbackId X).hom.app s.pt)
           rw [← aw, ← hu, aw, F.left_unitality (𝟙 X)]; exact (bq (_ ≫ ·) (bm _ _)).trans (av _)
          rw [aw (s.ι.app j₁), c2, (F.pullback (𝟙 X)).map_comp]; simp only [aw]
          have U : s.ι.app B ≫ (F.pullbackId X).hom.app s.pt =
           (F.pullbackId X).hom.app _ ≫ (F.pullback (𝟙 X)).map (s.ι.app B) :=
           (F.pullbackId X).hom.naturality (s.ι.app B)
          rw [← aw ((F.pullbackId X).hom.app _), ← U, aw,
           ← aw ((F.pullback (𝟙 X)).map ((F.pullbackId X).hom.app s.pt)),
           F.right_unitality (𝟙 X), bl]
          refine (bq (M.map _ ≫ ·) (bq (s.ι.app B ≫ ·)
           ((bq (_ ≫ ·) (bm _ _)).trans (av _)))).trans ?_
          exact (aw _ _ _).symm.trans (bq (· ≫ _) (s.w (WithInitial.incl.preimage m)))
        · exact bA m
        · exact fa ((au _).trans (av _).symm) ((i X).hom_ext _ _)
        · exact (au _).trans (av _).symm } }
 let fc : (t : Cocone Dw) → Cocone M := fun t =>
  let g : X ⟶ t.pt.1 := (t.ι.app .star).1
  have K : ∀ j : J, (t.ι.app (.of j)).1 = g := fun j =>
   (au _).symm.trans (bq cC (t.w (WithInitial.starInitial.to (WithInitial.of j))))
  let fc : Cocone M :=
   { pt := (F.pullback g).obj t.pt.2
     ι :=
      { app := fun j => (t.ι.app (.of j)).2 ≫
         eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) (K j))
        naturality := fun {j₁ B} w => by
         have hw := t.w (WithInitial.incl.map w)
         have e2 : WithInitial.incl.preimage (WithInitial.incl.map w) = w :=
          WithInitial.incl.map_injective (WithInitial.incl.map_preimage _)
         have e0 : M.map w ≫ (F.pullbackId X).hom.app (M.obj B) ≫
          (F.pullback (𝟙 X)).map (t.ι.app (.of B)).2 ≫
          (F.pullbackComp (𝟙 X) (t.ι.app (.of B)).1).hom.app t.pt.2 ≫
          eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) ((au _).trans (K B))) =
          (t.ι.app (.of j₁)).2 ≫ eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) (K j₁)) := by
          have h0 : (Dw.map (WithInitial.incl.map w) ≫ t.ι.app (.of B)).2 ≫
           eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) (bq cC hw)) =
           (t.ι.app (.of j₁)).2 := fd hw
          change ((M.map (WithInitial.incl.preimage (WithInitial.incl.map w)) ≫
           (F.pullbackId X).hom.app (M.obj B)) ≫
           (F.pullback (𝟙 X)).map (t.ι.app (.of B)).2 ≫
           (F.pullbackComp (𝟙 X) (t.ι.app (.of B)).1).hom.app t.pt.2) ≫
           eqToHom _ = (t.ι.app (.of j₁)).2 at h0
          rw [e2] at h0
          have h0' := bq (· ≫ eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) (K j₁))) h0
          simp only [aw] at h0'
          exact (bq (M.map w ≫ ·) (bq (_ ≫ ·) (bq (_ ≫ ·) (bq (_ ≫ ·) (bl _ _).symm)))).trans h0'
         have U := (F.pullbackId X).hom.naturality (t.ι.app (.of B)).2; dsimp at U
         rw [← aw ((F.pullbackId X).hom.app _), ← U, aw,
          ← aw ((F.pullbackId X).hom.app _), F.left_unitality,
          bl] at e0
         simpa using e0 } }
  fc
 have c1 : IsColimit z :=
  { desc := fun t => ⟨(t.ι.app .star).1, hs.desc (fc t)⟩
    fac := fun t a => by
     rcases a with j | _
     · have K : (t.ι.app (.of j)).1 = (t.ι.app .star).1 := (au _).symm.trans (bq cC
         (t.w (WithInitial.starInitial.to (WithInitial.of j))))
       refine fa ((au _).trans K.symm) ?_
       change ((s.ι.app j ≫ (F.pullbackId X).hom.app s.pt) ≫
        (F.pullback (𝟙 X)).map (hs.desc (fc t)) ≫
        (F.pullbackComp (𝟙 X) (t.ι.app .star).1).hom.app t.pt.2) ≫
        eqToHom _ = (t.ι.app (.of j)).2
       simp only [aw]; have U := (F.pullbackId X).hom.naturality (hs.desc (fc t))
       dsimp at U
       rw [← aw ((F.pullbackId X).hom.app _), ← U, aw,
        ← aw ((F.pullbackId X).hom.app _), F.left_unitality, bl]
       have f2 : s.ι.app j ≫ hs.desc (fc t) = (t.ι.app (.of j)).2 ≫
        eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) K) :=
        hs.fac (fc t) j
       refine ((aw (s.ι.app j) (hs.desc (fc t)) _).symm.trans
        ((bq (· ≫ _) f2).trans (aw _ _ _))).trans ?_
       exact (bq (_ ≫ ·) ((bl _ _).trans (bm _ _))).trans (av _)
     · exact fa (au _) ((i X).hom_ext _ _)
    uniq := fun t m hm => by
     have d1 : m.1 = (t.ι.app .star).1 := (au m.1).symm.trans (bq cC (hm .star)); refine fa d1 ?_
     rcases m with ⟨mb, mf⟩; dsimp at d1 hm ⊢; subst d1; rw [bm, av]; refine hs.hom_ext fun j => ?_
     rw [hs.fac]; have d0 := hm (.of j)
     have h0 : (z.ι.app (.of j) ≫ (⟨(t.ι.app .star).1, mf⟩ : z.pt ⟶ t.pt)).2 ≫
      eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) (bq cC d0)) = (t.ι.app (.of j)).2 :=
      fd d0
     change ((s.ι.app j ≫ (F.pullbackId X).hom.app s.pt) ≫ (F.pullback (𝟙 X)).map mf ≫
      (F.pullbackComp (𝟙 X) (t.ι.app .star).1).hom.app t.pt.2) ≫ eqToHom _ =
      (t.ι.app (.of j)).2 at h0
     simp only [aw] at h0; have U := (F.pullbackId X).hom.naturality mf
     dsimp at U
     have e4 : (t.ι.app (.of j)).1 = (t.ι.app .star).1 := ((au _).symm.trans (bq cC d0)).symm
     rw [← aw ((F.pullbackId X).hom.app _), ← U, aw,
      ← aw ((F.pullbackId X).hom.app _), F.left_unitality,
      bl] at h0
     have h1 := bq (· ≫ eqToHom (bq (fun k => (F.pullback k).obj t.pt.2) e4)) h0
     simp only [aw, bl] at h1
     exact (bq (s.ι.app j ≫ ·) ((bq (mf ≫ ·) (bm _ _)).trans (av mf))).symm.trans h1 }
 let E := isColimitOfPreserves (coyoneda.obj (op (A))) c1
 have G : IsEmpty (A ⟶ Dw.obj .star) := ⟨D f0⟩
 let d : ∀ N : F.Fiber X, (L.obj (A).2 ⟶ N) ≃ { φ : A ⟶ ⟨X, N⟩ // φ.1 = f } := fun N =>
  (a3.homEquiv (A).2 N).trans
   { toFun := fun Q => ⟨⟨f, Q⟩, rfl⟩
     invFun := fun ⟨φ, b1⟩ => φ.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj N) b1)
     left_inv := fun Q => av Q
     right_inv := fun ⟨φ, b1⟩ => bt (fa b1.symm (by simp only [aw, bl, bm, av])) }
 let p : ∀ g : (A).1 ⟶ X, Decidable (g = f) := fun g => Classical.propDecidable _
 let e : ∀ r : Cocone (M ⋙ coyoneda.obj (op (L.obj (A).2))),
  Cocone (Dw ⋙ coyoneda.obj (op (A))) := fun r =>
  { pt := PUnit ⊕ r.pt
    ι :=
     { app := fun
        | .star => am fun l => bC (G.false l)
        | .of j => am fun l =>
         @dite _ (l.1 = f) (p l.1) (fun h => Sum.inr (r.ι.app j ((d (M.obj j)).symm ⟨l, h⟩)))
          (fun _ => Sum.inl ⟨⟩)
       naturality := fun {a b} m => by
        rcases a with j₁ | _ <;> rcases b with B | _
        · refine cN.{u} (fun l => ?_); let _ : ∀ g : (A).1 ⟶ X, Decidable (g = f) := p
          have a0 : l.1 ≫ 𝟙 X = l.1 := av l.1; change dite (l.1 ≫ 𝟙 X = f) _ _ = dite (l.1 = f) _ _
          by_cases h : l.1 = f
          · rw [dif_pos (a0.trans h), dif_pos h]; refine bq Sum.inr ?_
            have e1 := ac (r.w (WithInitial.incl.preimage m)) ((d (M.obj j₁)).symm ⟨l, h⟩)
            change r.ι.app B ((d (M.obj j₁)).symm ⟨l, h⟩ ≫
             M.map (WithInitial.incl.preimage m)) = _ at e1
            refine Eq.trans ?_ e1
            refine bq (r.ι.app B) ((a3.homEquiv (A).2 (M.obj B)).injective ?_); dsimp [d]
            rw [aH, Adjunction.homEquiv_naturality_right, aH]
            rcases l with ⟨S, V⟩; dsimp at h ⊢; subst h
            change (V ≫ (F.pullback S).map (M.map (WithInitial.incl.preimage m) ≫
             (F.pullbackId X).hom.app _) ≫ (F.pullbackComp S (𝟙 X)).hom.app _) ≫
             eqToHom _ = (V ≫ eqToHom (Eq.refl _)) ≫
              (F.pullback S).map (M.map (WithInitial.incl.preimage m))
            refine Eq.trans ?_ (bq (· ≫ _) ((bq (V ≫ ·) (bm _ _)).trans (av V))).symm
            rw [(F.pullback S).map_comp]; simp only [aw]
            refine bq (V ≫ ·) ((bq ((F.pullback S).map _ ≫ ·) ?_).trans (av _))
            exact ((aw _ _ _).symm.trans (bq (· ≫ _)
             (F.right_unitality S _))).trans ((bl _ _).trans (bm _ _))
          · rw [dif_neg (fun hh => h (a0.symm.trans hh)), dif_neg h]
        · exact bA m
        · exact cN.{u} (fun l => bC (G.false l))
        · rfl } }
 have o : ∀ (j : J) (q : L.obj (A).2 ⟶ M.obj j),
  (d (M.obj j) q).1 ≫ z.ι.app (.of j) = (d s.pt (q ≫ s.ι.app j)).1 :=
  fun j q => fa (av f) (by
   change (a3.homEquiv A.2 (M.obj j) q ≫
    (F.pullback f).map (s.ι.app j ≫ (F.pullbackId X).hom.app s.pt) ≫
    (F.pullbackComp f (𝟙 X)).hom.app s.pt) ≫ eqToHom _ =
    a3.homEquiv A.2 s.pt (q ≫ s.ι.app j)
   rw [Adjunction.homEquiv_naturality_right, (F.pullback f).map_comp]; simp only [aw]
   refine bq (_ ≫ ·) ((bq ((F.pullback f).map (s.ι.app j) ≫ ·) ?_).trans (av _))
   exact ((aw _ _ _).symm.trans (bq (· ≫ _)
    (F.right_unitality f _))).trans ((bl _ _).trans (bm _ _)))
 have n : ∀ (r : Cocone (M ⋙ coyoneda.obj (op (L.obj (A).2)))) (Q : L.obj (A).2 ⟶ s.pt),
  ∃ y : r.pt, E.desc (e r) (d s.pt Q).1 = Sum.inr y := fun r Q => by
  let H := E.coconePointUniqueUpToIso
   (colimit.isColimit (Dw ⋙ coyoneda.obj (op (A))))
  obtain ⟨a, l, hψ⟩ := Types.jointly_surjective' (H.hom (d s.pt Q).1)
  have hψ' : l ≫ z.ι.app a = (d s.pt Q).1 := H.toEquiv.injective
   ((ac (E.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) a) l).trans hψ)
  rcases a with j | _
  · have R := ac (E.fac (e r) (.of j)) l
    change E.desc (e r) (l ≫ z.ι.app (.of j)) = (e r).ι.app (.of j) l at R
    have W : l.1 = f := (av l.1).symm.trans (bq cC hψ')
    let _ : ∀ g : (A).1 ⟶ X, Decidable (g = f) := p
    refine ⟨r.ι.app j ((d (M.obj j)).symm ⟨l, W⟩), ?_⟩; rw [← hψ', R]; exact dif_pos W
  · exact bC (G.false l)
 exact
  { desc := fun r => am fun Q => (n r Q).choose
    fac := fun r j => cN.{u} (fun q => Sum.inr.inj (by
     change Sum.inr (n r (q ≫ s.ι.app j)).choose = Sum.inr (r.ι.app j q)
     rw [← (n r (q ≫ s.ι.app j)).choose_spec, ← o j q]
     have R := ac (E.fac (e r) (.of j)) (d (M.obj j) q).1; refine R.trans ?_
     let _ : ∀ g : (A).1 ⟶ X, Decidable (g = f) := p; change dite ((d (M.obj j) q).1.1 = f) _ _ = _
     rw [dif_pos (d (M.obj j) q).2]
     exact bq (fun u => Sum.inr (r.ι.app j u)) ((d (M.obj j)).symm_apply_apply q)))
    uniq := fun r m hm => cN.{u} (fun Q => by
     let H := E.coconePointUniqueUpToIso
      (colimit.isColimit (Dw ⋙ coyoneda.obj (op (A))))
     obtain ⟨a, l, hψ⟩ := Types.jointly_surjective' (H.hom (d s.pt Q).1)
     have hψ' : l ≫ z.ι.app a = (d s.pt Q).1 := H.toEquiv.injective
      ((ac (E.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) a) l).trans hψ)
     rcases a with j | _
     · have W : l.1 = f := (av l.1).symm.trans (bq cC hψ')
       let q : L.obj (A).2 ⟶ M.obj j := (d (M.obj j)).symm ⟨l, W⟩
       have b2 : (d (M.obj j) q).1 = l := bq Subtype.val ((d (M.obj j)).apply_symm_apply ⟨l, W⟩)
       have c0 : q ≫ s.ι.app j = Q := (d s.pt).injective (bt
        ((o j q).symm.trans ((bq (· ≫ z.ι.app (.of j)) b2).trans hψ')))
       rw [← c0]
       have d2 : E.desc (e r) (d s.pt (q ≫ s.ι.app j)).1 = Sum.inr (r.ι.app j q) := by
        rw [← o j q]; refine (ac (E.fac (e r) (.of j)) (d (M.obj j) q).1).trans ?_
        dsimp [e]; rw [dif_pos (d (M.obj j) q).2]
        exact bq (fun x => Sum.inr (r.ι.app j x)) ((d (M.obj j)).symm_apply_apply q)
       exact (ac (hm j) q).trans (Sum.inr.inj (d2.symm.trans (n r (q ≫ s.ι.app j)).choose_spec))
     · exact bC (G.false l)) }
private lemma fm {E : Type u₂} [Category.{u} E]
 (hE : IsPresheafCategory.{u} E) {K : Type u} (T : K → E)
 (d : ∀ X : E, IsTiny.{u} X → ∃ i : K, bD (X ≅ T i))
 {P Q : E} (c : P ⟶ Q)
 (h : ∀ k : K, bE (fun g : T k ⟶ P => g ≫ c)) : IsIso c := by
 obtain ⟨S, _, ⟨b⟩⟩ := hE
 have _ : IsIso (b.1.map c) := by
  rw [bV]; intro s; rw [bW]
  obtain ⟨k, ⟨j⟩⟩ := d (b.2.obj (yoneda.obj s.unop)) (cU.{u} b.symm (cV.{u} s.unop))
  let a : ∀ Z : E, (yoneda.obj s.unop ⟶ b.1.obj Z) ≃ (T k ⟶ Z) := fun Z =>
   (b.symm.toAdjunction.homEquiv (yoneda.obj s.unop) Z).symm.trans
    { toFun := fun f => j.inv ≫ f, invFun := fun f => j.hom ≫ f
      left_inv := fun f => (aw _ _ _).symm.trans ((bq (· ≫ f) j.hom_inv_id).trans (au f))
      right_inv := fun f => (aw _ _ _).symm.trans ((bq (· ≫ f) j.inv_hom_id).trans (au f)) }
  have hnat : ∀ {l m : E} (u : l ⟶ m) (x : yoneda.obj s.unop ⟶ b.1.obj l),
   a l x ≫ u = a m (x ≫ b.1.map u) := fun u x => by
   dsimp [a]; rw [aw, ← Adjunction.homEquiv_naturality_right_symm]
  have e : ∀ x, yonedaEquiv (yonedaEquiv.symm x ≫ b.1.map c) = (b.1.map c).app s x :=
   fun x => bq ((b.1.map c).app s) (yonedaEquiv.apply_symm_apply x)
  refine ⟨fun o n p => yonedaEquiv.symm.injective ((a P).injective ((h k).1 ?_)), fun y => ?_⟩
  · have hx' := yonedaEquiv.injective ((e o).trans (p.trans (e n).symm))
    exact (hnat c _).trans ((bq (a Q) hx').trans (hnat c _).symm)
  · obtain ⟨g, hg⟩ := (h k).2 (a Q (yonedaEquiv.symm y))
    refine ⟨yonedaEquiv ((a P).symm g), yonedaEquiv.symm.injective ((a Q).injective ?_)⟩
    rw [← e, aI, aI, ← hnat c, aH]; exact hg
 exact isIso_of_fully_faithful b.1 c
private lemma fo {B : Type u₁} [Category.{u} B] (F : ClovenIndexedCategory B) {e b X Y : B}
 (u : e ⟶ b) (d : b ⟶ Y) (a₁ : b ⟶ X) (f : X ⟶ Y) (a₂ : e ⟶ X)
 (a : d = a₁ ≫ f) (hw : u ≫ a₁ = a₂) (N : F.Fiber Y) :
 (F.pullbackComp u d).hom.app N ≫ eqToHom (bq (fun k => (F.pullback k).obj N)
   ((bq (u ≫ ·) a).trans ((aw u a₁ f).symm.trans (bq (· ≫ f) hw)))) ≫
  (F.pullbackComp a₂ f).inv.app N =
 (F.pullback u).map (eqToHom (bq (fun k => (F.pullback k).obj N) a) ≫
  (F.pullbackComp a₁ f).inv.app N) ≫
  (F.pullbackComp u a₁).hom.app ((F.pullback f).obj N) ≫
  eqToHom (bq (fun k => (F.pullback k).obj ((F.pullback f).obj N)) hw) := by
 subst a; subst hw; simp only [bm, au, av]
 have c := bq (· ≫ eqToHom (bq (fun k => (F.pullback k).obj N)
  (aw u a₁ f).symm)) (F.associativity u a₁ f N)
 simp only [aw, bl, bm, av] at c; rw [← aw]; apply ((F.pullbackComp (u ≫ a₁) f).app N).comp_inv_eq.2
 refine Eq.trans ?_ ((bq ((F.pullback u).map ((F.pullbackComp a₁ f).inv.app N) ≫ ·) c).trans
   (aw ((F.pullback u).map ((F.pullbackComp a₁ f).inv.app N)) _ _).symm)
 rw [← aw ((F.pullback u).map _), ← (F.pullback u).map_comp, bT, (F.pullback u).map_id, au]
private lemma fp {B : Type u₁} [Category.{u} B]
 (F : ClovenIndexedCategory B) {X : B} {c b : F.Fiber X} (d : c ⟶ b)
 (l : (⟨X, b⟩ : cD F) ⟶ ⟨X, c⟩)
 (e : (⟨𝟙 X, d ≫ (F.pullbackId X).hom.app b⟩ : (⟨X, c⟩ : cD F) ⟶ ⟨X, b⟩) ≫ l = 𝟙 _)
 (j : l ≫ (⟨𝟙 X, d ≫ (F.pullbackId X).hom.app b⟩ : (⟨X, c⟩ : cD F) ⟶ ⟨X, b⟩) = 𝟙 _) : IsIso d := by
 have i : l.1 = 𝟙 X := (au l.1).symm.trans (bq cC e); rcases l with ⟨n, a⟩; dsimp at i; subst i
 refine ⟨⟨a ≫ (F.pullbackId X).inv.app c, ?_, ?_⟩⟩
 · have k : d ≫ (F.pullbackId X).hom.app b ≫ (F.pullback (𝟙 X)).map a ≫
    (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app c ≫
    eqToHom (bq (fun g => (F.pullback g).obj c) (au (𝟙 X))) =
    (F.pullbackId X).hom.app c := by
    have h := fd e
    change ((d ≫ (F.pullbackId X).hom.app b) ≫ (F.pullback (𝟙 X)).map a ≫
     (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app c) ≫ eqToHom _ =
     (F.pullbackId X).hom.app c at h
    simpa only [aw] using h
   have m : a ≫ (F.pullbackId X).hom.app ((F.pullback (𝟙 X)).obj c) =
    (F.pullbackId X).hom.app b ≫ (F.pullback (𝟙 X)).map a :=
    (F.pullbackId X).hom.naturality a
   rw [← aw ((F.pullbackId X).hom.app b), ← m, aw,
    ← aw ((F.pullbackId X).hom.app _), F.left_unitality,
    bl, bm _ _] at k
   have h0' : d ≫ a = (F.pullbackId X).hom.app c := (bq (d ≫ ·) (av a)).symm.trans k
   exact (aw _ _ _).symm.trans ((bq (· ≫ _) h0').trans ((F.pullbackId X).hom_inv_id_app c))
 · have k : a ≫ (F.pullback (𝟙 X)).map (d ≫ (F.pullbackId X).hom.app b) ≫
    (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app b ≫
    eqToHom (bq (fun g => (F.pullback g).obj b) (av (𝟙 X))) =
    (F.pullbackId X).hom.app b := by
    have h := fd j
    change (a ≫ (F.pullback (𝟙 X)).map (d ≫ (F.pullbackId X).hom.app b) ≫
     (F.pullbackComp (𝟙 X) (𝟙 X)).hom.app b) ≫ eqToHom _ =
     (F.pullbackId X).hom.app b at h
    simpa only [aw] using h
   rw [(F.pullback (𝟙 X)).map_comp] at k; simp only [aw] at k
   rw [← aw ((F.pullback (𝟙 X)).map ((F.pullbackId X).hom.app b)),
    F.right_unitality (𝟙 X), bl, bm _ _] at k
   have h0' : a ≫ (F.pullback (𝟙 X)).map d = (F.pullbackId X).hom.app b :=
    (bq (a ≫ ·) (av _)).symm.trans k
   have m : (F.pullback (𝟙 X)).map d ≫ (F.pullbackId X).inv.app b =
    (F.pullbackId X).inv.app c ≫ d := (F.pullbackId X).inv.naturality d
   rw [aw, ← m]
   exact (aw _ _ _).symm.trans ((bq (· ≫ _) h0').trans ((F.pullbackId X).hom_inv_id_app b))
private lemma fp0 {B : Type u₁} [Category.{u} B] (F : ClovenIndexedCategory B) {X Y Z : B}
  (g : X ⟶ Y) (h : Y ⟶ Z) (k : X ⟶ Z) (hk : k = g ≫ h) {M : F.Fiber Z} {N : F.Fiber X}
  (u : N ⟶ (F.pullback k).obj M) :
  (u ≫ eqToHom (bq (fun t => (F.pullback t).obj M) hk) ≫ (F.pullbackComp g h).inv.app M) ≫
   (F.pullbackComp g h).hom.app M ≫ eqToHom (bq (fun t => (F.pullback t).obj M) hk.symm) = u := by
 subst hk; simp only [bm, aw, av, Iso.inv_hom_id_app]
private lemma fp1 {B : Type u₁} [Category.{u} B] (F : ClovenIndexedCategory B) {W X P Q : B}
  {u : W ⟶ X} {g1 : X ⟶ P} {g2 : W ⟶ P} {v : X ⟶ Q} {f : P ⟶ Q} {q1 : W ⟶ Q} (hg : u ≫ g1 = g2)
  (hv : v = g1 ≫ f) (hq2 : q1 = g2 ≫ f) (hq1 : q1 = u ≫ v) {M0 : F.Fiber W} {M1 : F.Fiber X}
  {C1 : F.Fiber P} {M2 : F.Fiber Q} {q2 : M0 ⟶ (F.pullback q1).obj M2}
  {m2 : M0 ⟶ (F.pullback u).obj M1} {v2 : M1 ⟶ (F.pullback v).obj M2}
  {η : M1 ⟶ (F.pullback g1).obj C1} {v1 : C1 ⟶ (F.pullback f).obj M2}
  (hq : q2 ≫ eqToHom (bq (fun k => (F.pullback k).obj M2) hq1) =
   m2 ≫ (F.pullback u).map v2 ≫ (F.pullbackComp u v).hom.app M2)
  (he : η ≫ (F.pullback g1).map v1 =
   v2 ≫ eqToHom (bq (fun k => (F.pullback k).obj M2) hv) ≫ (F.pullbackComp g1 f).inv.app M2) :
  q2 ≫ eqToHom (bq (fun k => (F.pullback k).obj M2) hq2) ≫ (F.pullbackComp g2 f).inv.app M2 =
   (m2 ≫ (F.pullback u).map η ≫ (F.pullbackComp u g1).hom.app C1 ≫
    eqToHom (bq (fun k => (F.pullback k).obj C1) hg)) ≫ (F.pullback g2).map v1 := by
 subst hg hv hq1; simp only [bm, au, av] at hq he ⊢; rw [hq]; simp only [aw]
 have h0 := fo F u (g1 ≫ f) g1 f (u ≫ g1) rfl rfl M2; simp only [bm, au, av] at h0
 rw [← (F.pullbackComp u g1).hom.naturality v1, Functor.comp_map, ← aw ((F.pullback u).map η),
  ← (F.pullback u).map_comp, he, (F.pullback u).map_comp]
 exact (bq (m2 ≫ ·) (bq ((F.pullback u).map v2 ≫ ·) h0)).trans (bq (m2 ≫ ·) (aw _ _ _).symm)
private structure fpI {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory B} {K : Type u}
  (T : K → cD F) (S : K → Prop) : Type u where
 k : K
 hk : S k
private abbrev fpC {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory B} {K : Type u}
  (T : K → cD F) (S : K → Prop) : ar (fpI T S) where
 Hom i j := T i.1 ⟶ T j.1
 id i := 𝟙 (T i.1)
 comp f g := f ≫ g
private instance {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory B} {K : Type u}
  (T : K → cD F) (S : K → Prop) : ar (fpI T S) := fpC T S
private abbrev fpM {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory B} {K : Type u}
  (T : K → cD F) (S : K → Prop) : fpI T S ⥤ cD F where
 obj i := T i.1
 map f := f
private abbrev fpP {B : Type u₁} [Category.{u} B] {F : ClovenIndexedCategory B} {K : Type u}
  (T : K → cD F) (S : K → Prop) : fpI T S ⥤ B where
 obj i := (T i.1).1
 map w := w.1
private noncomputable def fp2 {C : Type u} [SmallCategory C]
  (F : ClovenIndexedCategory.{u, u + 1, u₂} (Cᵒᵖ ⥤ Type u))
  {a2 : ∀ {X Y : Cᵒᵖ ⥤ Type u}, (X ⟶ Y) → F.Fiber X ⥤ F.Fiber Y}
  (b : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), a2 f ⊣ F.pullback f) {K : Type u} (T : K → cD F)
  (S : K → Prop) (X : Cᵒᵖ ⥤ Type u) : a4 (fpP T S) X ⥤ F.Fiber X :=
 let c : ∀ {Y : Cᵒᵖ ⥤ Type u} (a : a4 (fpP T S) Y), F.Fiber Y :=
  fun a => (a2 a.hom).obj (T a.1.1).2
 { obj := fun a => c a
   map := fun {a₁ a₂} m =>
    ((b a₁.hom).homEquiv (T a₁.1.1).2 (c a₂)).symm
     (m.1.2 ≫ (F.pullback m.1.1).map ((b a₂.hom).unit.app _) ≫
      (F.pullbackComp m.1.1 a₂.hom).hom.app _ ≫
      eqToHom (bq (fun k => (F.pullback k).obj (c a₂)) (aa m)))
   map_id := fun a => ((b a.hom).homEquiv (T a.1.1).2 (c a)).injective (by
    rw [aH]
    refine Eq.trans ?_ ((bq ((b a.hom).unit.app _ ≫ ·)
     (zI (F.pullback a.hom) (c a))).trans (av _)).symm
    change (F.pullbackId _).hom.app _ ≫ (F.pullback (𝟙 _)).map ((b a.hom).unit.app _) ≫
     (F.pullbackComp (𝟙 _) a.hom).hom.app _ ≫ eqToHom _ = (b a.hom).unit.app _
    have hn := (F.pullbackId (T a.1.1).1).hom.naturality ((b a.hom).unit.app (T a.1.1).2)
    refine (aw _ _ _).symm.trans ((bq (· ≫ _) hn.symm).trans ?_)
    refine (aw _ _ _).trans ((bq (_ ≫ ·) (((aw _ _ _).symm.trans (bq (· ≫ _)
      (F.left_unitality a.hom _))).trans ((bl _ _).trans (bm _ _)))).trans (av _)))
   map_comp := fun {a₁ a₂ a3} m₁ m₂ => ((b a₁.hom).homEquiv (T a₁.1.1).2 (c a3)).injective (by
    rw [aH, Adjunction.homEquiv_naturality_right, aH]
    change (m₁.1.2 ≫ (F.pullback m₁.1.1).map m₂.1.2 ≫ (F.pullbackComp m₁.1.1 m₂.1.1).hom.app _) ≫
     (F.pullback (m₁.1.1 ≫ m₂.1.1)).map ((b a3.hom).unit.app _) ≫
     (F.pullbackComp _ a3.hom).hom.app _ ≫ eqToHom _ =
     (m₁.1.2 ≫ (F.pullback m₁.1.1).map ((b a₂.hom).unit.app _) ≫
      (F.pullbackComp m₁.1.1 a₂.hom).hom.app _ ≫ eqToHom _) ≫
     (F.pullback a₁.hom).map (((b a₂.hom).homEquiv _ _).symm _)
    simp only [aw]
    let u₂ : c a₂ ⟶ c a3 := ((b a₂.hom).homEquiv (T a₂.1.1).2 (c a3)).symm
     (m₂.1.2 ≫ (F.pullback m₂.1.1).map ((b a3.hom).unit.app (T a3.1.1).2) ≫
      (F.pullbackComp m₂.1.1 a3.hom).hom.app (c a3) ≫
      eqToHom (bq (fun k => (F.pullback k).obj (c a3)) (aa m₂)))
    have d1 : ∀ {g1 g2 : (T a₁.1.1).1 ⟶ X} (hw : g1 = g2),
     eqToHom (bq (fun k => (F.pullback k).obj (c a₂)) hw) ≫ (F.pullback g2).map u₂ =
      (F.pullback g1).map u₂ ≫ eqToHom (bq (fun k => (F.pullback k).obj (c a3)) hw) := by
     rintro _ _ rfl; simp only [bm, au, av]
    have l7 := (F.pullbackComp m₁.1.1 a₂.hom).hom.naturality u₂
    have l9 : (b a₂.hom).unit.app (T a₂.1.1).2 ≫ (F.pullback a₂.hom).map u₂ =
     (b a₂.hom).homEquiv _ _ u₂ := ((b a₂.hom).homEquiv_unit _ _ u₂).symm
    refine Eq.trans ?_ (bq (m₁.1.2 ≫ ·) (bq (_ ≫ ·) (bq (_ ≫ ·) (d1 (aa m₁)).symm)))
    refine Eq.trans ?_ (bq (m₁.1.2 ≫ ·) (bq (_ ≫ ·) ((bq (· ≫ _) l7).trans
     (aw ((F.pullbackComp m₁.1.1 a₂.hom).hom.app (c a₂))
      ((F.pullback (m₁.1.1 ≫ a₂.hom)).map u₂) _))))
    refine Eq.trans ?_ (bq (m₁.1.2 ≫ ·) ((aw ((F.pullback m₁.1.1).map ((b a₂.hom).unit.app _))
     ((F.pullback m₁.1.1).map ((F.pullback a₂.hom).map u₂)) _).trans
     (bq ((F.pullback m₁.1.1).map ((b a₂.hom).unit.app _) ≫ ·)
      (aw ((F.pullback m₁.1.1).map ((F.pullback a₂.hom).map u₂))
       ((F.pullbackComp m₁.1.1 a₂.hom).hom.app (c a3)) _).symm)))
    rw [← (F.pullback m₁.1.1).map_comp, l9, aH]
    have e0 := (F.pullbackComp m₁.1.1 m₂.1.1).hom.naturality ((b a3.hom).unit.app (T a3.1.1).2)
    dsimp at e0; simp only [ae, aw]; rw [← aw ((F.pullbackComp m₁.1.1 m₂.1.1).hom.app _), ← e0]
    simp only [aw]; congr 3; have h0 := F.associativity m₁.1.1 m₂.1.1 a3.hom (c a3)
    have k0 : ∀ {g1 g2 : (T a₂.1.1).1 ⟶ X} (hw : g1 = g2), (F.pullback m₁.1.1).map
      (eqToHom (bq (fun k => (F.pullback k).obj (c a3)) hw)) ≫
      (F.pullbackComp m₁.1.1 g2).hom.app (c a3) =
     (F.pullbackComp m₁.1.1 g1).hom.app (c a3) ≫
      eqToHom (bq (fun k => (F.pullback k).obj (c a3)) (bq (m₁.1.1 ≫ ·) hw)) := by
     rintro _ _ rfl; simp only [bm, af, au, av]
    rw [← aw ((F.pullback m₁.1.1).map (eqToHom _)), k0 (aa m₂)]
    have k8 := bq (· ≫ eqToHom (bq (fun k => (F.pullback k).obj (c a3))
     ((bq (m₁.1.1 ≫ ·) (aa m₂)).trans (aa m₁)))) h0
    simp only [aw, bl] at k8 ⊢; exact k8.symm) }
private lemma fp3 {C : Type u} [SmallCategory C]
  (F : ClovenIndexedCategory.{u, u + 1, u₂} (Cᵒᵖ ⥤ Type u))
  {a2 : ∀ {X Y : Cᵒᵖ ⥤ Type u}, (X ⟶ Y) → F.Fiber X ⥤ F.Fiber Y}
  (b : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), a2 f ⊣ F.pullback f) {K : Type u} (T : K → cD F)
  (S : K → Prop) (P : cD F) :
  ∃ η : (fe (fp2 F b T S P.1)).obj P.2 ≅ ((fh F (fpM T S)).obj P).2,
   ∀ a n, η.hom.app a n =
    ⟨⟨a.unop.hom, (b a.unop.hom).homEquiv (T a.unop.1.1).2 P.2 n⟩, rfl⟩ := by
 let d := fp2 F b T S
 refine ⟨al (fun a => aJ (((b a.unop.hom).homEquiv (T a.unop.1.1).2 P.2).trans
   { toFun := fun α => ⟨⟨a.unop.hom, α⟩, rfl⟩
     invFun := fun ⟨w, c3⟩ => w.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj P.2) c3)
     left_inv := fun α => by simp only [bm, av]
     right_inv := fun ⟨w, c3⟩ => bt (fa c3.symm (by simp only [aw, bl, bm, av])) }))
  (fun {a₁ a₂} m => cN.{u} (fun n => bt (fa (aa m.unop).symm (by
    have d1 : ∀ {g1 g2 : (T a₂.unop.1.1).1 ⟶ P.1} (hw : g1 = g2),
     eqToHom (bq (fun k => (F.pullback k).obj ((a2 a₁.unop.hom).obj (T a₁.unop.1.1).2)) hw) ≫
      (F.pullback g2).map n = (F.pullback g1).map n ≫
      eqToHom (bq (fun k => (F.pullback k).obj P.2) hw) := by
     rintro _ _ rfl
     exact (bq (· ≫ _) (bm _ _)).trans ((au _).trans ((av _).symm.trans (bq (_ ≫ ·) (bm _ _).symm)))
    have j1 := (F.pullbackComp m.unop.1.1 a₁.unop.hom).hom.naturality n
    change ((b a₂.unop.hom).homEquiv _ P.2 ((d P.1).map m.unop ≫ n)) ≫ eqToHom _ = m.unop.1.2 ≫
     (F.pullback m.unop.1.1).map ((b a₁.unop.hom).homEquiv _ P.2 n) ≫
     (F.pullbackComp m.unop.1.1 a₁.unop.hom).hom.app P.2
    have e3 := ((b a₁.unop.hom).homEquiv_unit _ _ n).symm
    have hr : (b a₂.unop.hom).homEquiv _ P.2 ((d P.1).map m.unop ≫ n) =
     (m.unop.1.2 ≫ (F.pullback m.unop.1.1).map ((b a₁.unop.hom).unit.app _) ≫
      (F.pullbackComp m.unop.1.1 a₁.unop.hom).hom.app _ ≫
      eqToHom (bq (fun k => (F.pullback k).obj ((a2 a₁.unop.hom).obj (T a₁.unop.1.1).2))
       (aa m.unop))) ≫ (F.pullback a₂.unop.hom).map n :=
     ((b a₂.unop.hom).homEquiv_naturality_right _ n).trans (bq (· ≫ _) (aH _ _))
    refine (bq (· ≫ _) hr).trans ?_
    have h1 : (eqToHom (bq (fun k => (F.pullback k).obj _) (aa m.unop)) ≫
      (F.pullback a₂.unop.hom).map n) ≫ eqToHom (bq (fun k => (F.pullback k).obj P.2)
       (aa m.unop).symm) = (F.pullback (m.unop.1.1 ≫ a₁.unop.hom)).map n :=
     (bq (· ≫ _) (d1 (aa m.unop))).trans ((aw _ _ _).trans ((bq (_ ≫ ·)
      ((bl _ _).trans (bm _ _))).trans (av _)))
    have h3 : (F.pullback m.unop.1.1).map ((b a₁.unop.hom).unit.app (T a₁.unop.1.1).2) ≫
      (F.pullback m.unop.1.1).map ((F.pullback a₁.unop.hom).map n) ≫
       (F.pullbackComp m.unop.1.1 a₁.unop.hom).hom.app P.2 =
     (F.pullback m.unop.1.1).map ((b a₁.unop.hom).homEquiv _ P.2 n) ≫
      (F.pullbackComp m.unop.1.1 a₁.unop.hom).hom.app P.2 :=
     (aw _ _ _).symm.trans (bq (· ≫ _) ((zC (F.pullback m.unop.1.1) _ _).symm.trans
      (bq (F.pullback m.unop.1.1).map e3)))
    simp only [aw]; exact bq (m.unop.1.2 ≫ ·) ((bq (_ ≫ ·) ((bq (_ ≫ ·)
     ((aw _ _ _).symm.trans h1)).trans j1.symm)).trans h3))))),
  fun _ _ => rfl⟩

/-- Beyond presheaf fibers: essential cocomplete strict-initial bifibrations. -/
theorem essentialStrictInitialBifibration_isPresheafCategory_iff
    {C : Type u} [SmallCategory C] (F : ClovenIndexedCategory.{u, u + 1, u₂} (Cᵒᵖ ⥤ Type u))
    (hF : IsEssentialStrictInitialBifibration F) :
    (IsPresheafCategory.{u} (IndexedGrothendieck F) ↔
      ∃ (I : Type u) (_ : SmallCategory I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)),
        IsIdempotentComplete I ∧
          ∃ Φ : IndexedGrothendieck F ≌ PresheafGrothendieck (displayedFamilial π),
            IsFibredEquivalence (IndexedGrothendieck.proj F)
              (PresheafGrothendieck.proj (displayedFamilial π)) Φ) ∧
    (IsPresheafCategory.{u} (IndexedGrothendieck F) →
      ∀ X : Cᵒᵖ ⥤ Type u, IsPresheafCategory.{u} (F.Fiber X)) := by
 obtain ⟨b2, j3, j0⟩ := hF; have _ : ∀ X, HasColimitsOfSize.{u, u} (F.Fiber X) := b2
 choose Z hZ using j3; have D : ∀ X, IsInitial (Z X) := fun X => (hZ X).1.some
 have G : ∀ (X : Cᵒᵖ ⥤ Type u) {M : F.Fiber X} (u : M ⟶ Z X), IsIso u := fun X {_} u => (hZ X).2 u
 have d2 : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), IsInitial ((F.pullback f).obj (Z Y)) :=
  fun {X Y} f => by
   have _ := (j0 f).2; exact IsInitial.isInitialObj (F.pullback f) (Z Y) (D Y)
 have h9 : ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), ∃ L : F.Fiber X ⥤ F.Fiber Y, bD (L ⊣ F.pullback f) :=
  fun f => (j0 f).1.exists_leftAdjoint
 obtain ⟨a2, j2⟩ : ∃ L : ∀ {X Y : Cᵒᵖ ⥤ Type u}, (X ⟶ Y) → F.Fiber X ⥤ F.Fiber Y,
   ∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), bD (L f ⊣ F.pullback f) :=
  ⟨fun f => (h9 f).choose, fun f => (h9 f).choose_spec⟩; clear h9
 obtain ⟨b⟩ : bD (∀ {X Y : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y), a2 f ⊣ F.pullback f) := ⟨fun f => (j2 f).some⟩
 let j4 : ∀ {P : cD F} {Y : Cᵒᵖ ⥤ Type u} (_ : bD (IsInitial P.2)),
  (P ⟶ ⟨Y, Z Y⟩) ≃ (P.1 ⟶ Y) := fun {P Y} hInit =>
  { toFun := fun w => w.1, invFun := fun f => ⟨f, hInit.some.to _⟩
    left_inv := fun w => fa rfl (hInit.some.hom_ext _ _), right_inv := fun _ => rfl }
 have U : ∀ {P : cD F} {Y : Cᵒᵖ ⥤ Type u}, ¬ bD (IsInitial P.2) → ∀ (w : P ⟶ ⟨Y, Z Y⟩), False :=
  fun {P Y} hni w => by
   let h3 : (F.pullback w.1).obj (Z Y) ≅ Z P.1 := (d2 w.1).uniqueUpToIso (D _)
   have _ : IsIso (w.2 ≫ h3.hom) := G P.1 _
   exact hni ⟨IsInitial.ofIso (D P.1) (asIso (w.2 ≫ h3.hom)).symm⟩
 have e1 : IsPresheafCategory.{u} (cD F) → ∃ (I : Type u) (_ : ar I) (π : I ⥤ (Cᵒᵖ ⥤ Type u)),
   aq I ∧ (∃ Φ : cD F ≌ cc (cg π), cd (cB F) (ca (cg π)) Φ) ∧
    (∀ X : Cᵒᵖ ⥤ Type u, bD (F.Fiber X ≌ ((a4 π X)ᵒᵖ ⥤ Type u))) := by
  intro hE; obtain ⟨m6, K, T, a0, c0⟩ := isPresheafCategory_tiny_small_skeleton hE
  have a1 : ∀ {P Q : cD F} (w : P ⟶ Q), (∀ k : K, bE (fun g : T k ⟶ P => g ≫ w)) → IsIso w :=
   fun w c3 => fm hE T c0 w c3
  let S0 : K → Prop := fun k => ¬ bD (IsInitial (T k).2); let I : Type u := fpI T S0
  have f0 : aq I := ⟨fun i e he => by
   obtain ⟨R, s, p, j9, l5⟩ := IsIdempotentComplete.idempotents_split (T i.1) e he
   obtain ⟨k, ⟨J⟩⟩ := c0 R (cT ⟨s, p, j9⟩ (a0 i.1))
   have l6 : ¬ bD (IsInitial (T k).2) := fun b1 =>
    U i.2 (p ≫ J.hom ≫ ⟨𝟙 (T k).1, b1.some.to _⟩)
   refine ⟨(⟨k, l6⟩ : I), (J.inv ≫ s : T k ⟶ T i.1), (p ≫ J.hom : T i.1 ⟶ T k), ?_, ?_⟩
   · change (J.inv ≫ s) ≫ (p ≫ J.hom) = 𝟙 (T k); rw [aw, ← aw s, j9, au, J.inv_hom_id]
   · change (p ≫ J.hom) ≫ (J.inv ≫ s) = e
     rw [aw, ← aw J.hom, J.hom_inv_id, au, l5]⟩
  let m5 : I ⥤ cD F := fpM T S0; let π : I ⥤ (Cᵒᵖ ⥤ Type u) := fpP T S0
  have E : ∀ (i : I) {W Y : Cᵒᵖ ⥤ Type u} (g : W ⟶ Y) (M : F.Fiber W),
   bE (fun (w : T i.1 ⟶ ⟨W, M⟩) =>
    (⟨w.1 ≫ g, w.2 ≫ (F.pullback w.1).map ((b g).unit.app M) ≫
     (F.pullbackComp w.1 g).hom.app ((a2 g).obj M)⟩ :
     T i.1 ⟶ ⟨Y, (a2 g).obj M⟩)) :=
   fun i {_ _} g M => fj Z D G d2 (T i.1) (a0 i.1) i.2 g (b g) M
  have x : ∀ (i : I) {X : Cᵒᵖ ⥤ Type u} (f : π.obj i ⟶ X), IsTiny.{u} ((a2 f).obj (T i.1).2) :=
   fun i {_} f => fl Z D G d2 (T i.1) (a0 i.1) i.2 f (j0 f).2 (b f) b2
  let c : ∀ {X : Cᵒᵖ ⥤ Type u} (a : a4 π X), F.Fiber X := fun a => (a2 a.hom).obj (T a.1.1).2
  let d : ∀ X : Cᵒᵖ ⥤ Type u, a4 π X ⥤ F.Fiber X := fp2 F b T S0
  have o : ∀ X : Cᵒᵖ ⥤ Type u, (d X).Full ∧ (d X).Faithful := fun X => by
   have k3 : (d X).FullyFaithful :=
    { preimage := fun {a₁ a₂} n => by
       let H : T a₁.1.1 ⟶ ⟨X, c a₂⟩ := ⟨a₁.hom, ((b a₁.hom).homEquiv (T a₁.1.1).2 (c a₂)) n⟩
       let hm := (E a₁.1 a₂.hom (T a₂.1.1).2).2 H
       exact a6 (hm.choose : a₁.1 ⟶ a₂.1) (bq cC hm.choose_spec)
      map_preimage := fun {a₁ a₂} n => by
       let H : T a₁.1.1 ⟶ ⟨X, c a₂⟩ := ⟨a₁.hom, ((b a₁.hom).homEquiv (T a₁.1.1).2 (c a₂)) n⟩
       set hm := (E a₁.1 a₂.hom (T a₂.1.1).2).2 H
       apply ((b a₁.hom).homEquiv (T a₁.1.1).2 (c a₂)).injective; dsimp [d, fp2]; rw [aH]
       have h8 : ∀ (χ : T a₁.1.1 ⟶ ⟨X, c a₂⟩) (l1 : (⟨hm.choose.1 ≫ a₂.hom,
         hm.choose.2 ≫ (F.pullback hm.choose.1).map ((b a₂.hom).unit.app _) ≫
          (F.pullbackComp hm.choose.1 a₂.hom).hom.app (c a₂)⟩ :
         T a₁.1.1 ⟶ ⟨X, c a₂⟩) = χ),
        hm.choose.2 ≫ (F.pullback hm.choose.1).map ((b a₂.hom).unit.app _) ≫
         (F.pullbackComp hm.choose.1 a₂.hom).hom.app (c a₂) ≫
         eqToHom (bq (fun k => (F.pullback k).obj (c a₂)) (bq cC l1)) = χ.2 := by
        rintro _ rfl; simp only [bm, av]
       exact h8 H hm.choose_spec
      preimage_map := fun {a₁ a₂} m => a9 _ _ (by
       apply (E a₁.1 a₂.hom (T a₂.1.1).2).1; dsimp [d, fp2]
       set hm := (E a₁.1 a₂.hom (T a₂.1.1).2).2 _
       refine hm.choose_spec.trans ?_; dsimp only [d, fp2]; rw [aH]
       exact fa (aa m).symm (by simp only [aw, bl, bm, av])) }
   exact ⟨k3.full, k3.faithful⟩
  have B : ∀ X : Cᵒᵖ ⥤ Type u, IsSmallTinyGenerator.{u} (d X).obj := by
   intro X; refine ⟨fun a => x a.1 a.hom, fun {M1 M2} α g3 => ?_⟩
   let w : (⟨X, M1⟩ : cD F) ⟶ ⟨X, M2⟩ := ⟨𝟙 X, α ≫ (F.pullbackId X).hom.app M2⟩
   obtain ⟨ρ, h4, h6⟩ := (a1 w fun k => by
    by_cases b1 : bD (IsInitial (T k).2)
    · obtain ⟨hi⟩ := b1
      exact ⟨fun c2 c1 h => fa ((av c2.1).symm.trans ((bq cC h).trans (av c1.1))) (hi.hom_ext _ _),
       fun θ => ⟨⟨θ.1, hi.to _⟩, fa (av θ.1) (hi.hom_ext _ _)⟩⟩
    · let i : I := ⟨k, b1⟩
      have hcomm : ∀ {N : F.Fiber X} (H : T k ⟶ ⟨X, M1⟩), ((b H.1).homEquiv (T k).2 M2).symm
        ((H ≫ w).2 ≫ eqToHom (bq (fun g => (F.pullback g).obj M2) (av H.1))) =
       ((b H.1).homEquiv (T k).2 M1).symm H.2 ≫ α := fun H => by
       apply ((b H.1).homEquiv (T k).2 M2).injective
       rw [aH, Adjunction.homEquiv_naturality_right, aH]
       change (H.2 ≫ (F.pullback H.1).map (α ≫ (F.pullbackId X).hom.app M2) ≫
        (F.pullbackComp H.1 (𝟙 X)).hom.app M2) ≫ eqToHom _ = _
       rw [(F.pullback H.1).map_comp]; simp only [aw]
       refine bq (H.2 ≫ ·) ((bq ((F.pullback H.1).map α ≫ ·) ?_).trans (av _))
       exact ((aw _ _ _).symm.trans (bq (· ≫ _)
        (F.right_unitality H.1 _))).trans ((bl _ _).trans (bm _ _))
      refine ⟨fun c2 c1 h => ?_, fun θ => ?_⟩
      · have hb : c2.1 = c1.1 := (av c2.1).symm.trans ((bq cC h).trans (av c1.1))
        rcases c2 with ⟨b₁, f1⟩; rcases c1 with ⟨b₂, f2⟩; dsimp only at hb; subst hb
        refine bq (IndexedGrothendieck.Hom.mk b₁) ?_
        let a : a4 π X := a5 (Y := i) (b₁ : π.obj i ⟶ X)
        have h5 : (⟨b₁, f1⟩ : T k ⟶ ⟨X, M1⟩) ≫ w = (⟨b₁, f2⟩ : T k ⟶ ⟨X, M1⟩) ≫ w := h
        have m0 : ((⟨b₁, f1⟩ : T k ⟶ ⟨X, M1⟩) ≫ w).2 = ((⟨b₁, f2⟩ : T k ⟶ ⟨X, M1⟩) ≫ w).2 :=
         ((av _).symm.trans (bq (_ ≫ ·) (bm _ _).symm)).trans (fd h5)
        have j5 : ((b b₁).homEquiv (T k).2 M1).symm f1 ≫ α =
         ((b b₁).homEquiv (T k).2 M1).symm f2 ≫ α :=
         (@hcomm M1 ⟨b₁, f1⟩).symm.trans ((bq (fun u =>
          ((b b₁).homEquiv (T k).2 M2).symm (u ≫
           eqToHom (bq (fun g => (F.pullback g).obj M2) (av b₁))))
          m0).trans (@hcomm M1 ⟨b₁, f2⟩))
        exact ((b b₁).homEquiv (T k).2 M1).symm.injective ((g3 a).1 j5)
      · let a : a4 π X := a5 (Y := i) (θ.1 : π.obj i ⟶ X)
        obtain ⟨n, g0⟩ := (g3 a).2 (((b θ.1).homEquiv (T k).2 M2).symm θ.2)
        let H : T k ⟶ ⟨X, M1⟩ := ⟨θ.1, (b θ.1).homEquiv (T k).2 M1 n⟩; refine ⟨H, fa (av θ.1) ?_⟩
        exact ((b θ.1).homEquiv (T k).2 M2).symm.injective ((@hcomm M1 H).trans
         ((bq (· ≫ α) (((b θ.1).homEquiv (T k).2 M1).symm_apply_apply n)).trans g0))).1
   exact fp F α ρ h4 h6
  let y : cD F ⥤ cc (cg π) := fh F m5
  obtain ⟨l, A⟩ : ∃ hI : ∀ P : cD F, (fe (d P.1)).obj P.2 ≅ (y.obj P).2,
    ∀ P a n, (hI P).hom.app a n =
     ⟨⟨a.unop.hom, (b a.unop.hom).homEquiv (T a.unop.1.1).2 P.2 n⟩, rfl⟩ :=
   ⟨fun P => (fp3 F b T S0 P).choose, fun P => (fp3 F b T S0 P).choose_spec⟩
  have t : ∀ X : Cᵒᵖ ⥤ Type u, (fe (d X)).IsEquivalence := fun X =>
   have ⟨_, _⟩ := o X
   (da (d X) (bX (d X)) (B X).1 (fun _ _ f hf => (B X).2 f hf)).isEquivalence_functor
  have z : ∀ {P Q : cD F} (f : P.1 ⟶ Q.1) (γ : (y.obj P).2 ⟶ (tF ((cg π).map f)).op ⋙ (y.obj Q).2),
   ∃ τ : (fe (d P.1)).obj P.2 ⟶ (fe (d P.1)).obj ((F.pullback f).obj Q.2), ∀ a n, τ.app a n =
     ((b a.unop.hom).homEquiv (T a.unop.1.1).2 ((F.pullback f).obj Q.2)).symm
      ((γ.app a ((l P).hom.app a n)).1.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2)
        (γ.app a ((l P).hom.app a n)).2) ≫
       (F.pullbackComp a.unop.hom f).inv.app Q.2) :=
   by
   clear a1 f0 E x o B t
   have hdm : ∀ {X} {x z : a4 π X} (w : x ⟶ z), (b x.hom).homEquiv _ _ ((d X).map w) =
    w.1.2 ≫ (F.pullback w.1.1).map ((b z.hom).unit.app _) ≫
     (F.pullbackComp w.1.1 z.hom).hom.app _ ≫
     eqToHom (bq (fun k => (F.pullback k).obj (c z)) (aa w)) := fun _ => by
    dsimp only [d, fp2]; exact aH _ _
   intro P Q f γ
   let fn : ∀ a : (a4 π P.1)ᵒᵖ, ((d P.1).obj a.unop ⟶ P.2) →
     ((d P.1).obj a.unop ⟶ (F.pullback f).obj Q.2) := fun a n =>
    let q := γ.app a ((l P).hom.app a n)
    ((b a.unop.hom).homEquiv (T a.unop.1.1).2 ((F.pullback f).obj Q.2)).symm
     (q.1.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2) q.2) ≫
      (F.pullbackComp a.unop.hom f).inv.app Q.2)
   refine ⟨{ app := fun a => am (fn a), naturality := ?_ }, fun _ _ => rfl⟩
   intro a₁ a₂ m; refine cN.{u} (fun n => ?_)
   change fn a₂ ((d P.1).map m.unop ≫ n) = (d P.1).map m.unop ≫ fn a₁ n
   have d0 := bq Subtype.val (ac (γ.naturality m) ((l P).hom.app a₁ n))
   have hP : (l P).hom.app a₂ ((d P.1).map m.unop ≫ n) =
    (y.obj P).2.map m ((l P).hom.app a₁ n) := ac ((l P).hom.naturality m) n
   change (γ.app a₂ ((y.obj P).2.map m ((l P).hom.app a₁ n))).1 =
    (show T a₂.unop.1.1 ⟶ T a₁.unop.1.1 from m.unop.1) ≫
     (γ.app a₁ ((l P).hom.app a₁ n)).1 at d0
   rw [← hP] at d0; have hm0 := hdm m.unop; dsimp only [fn]
   apply ((b a₂.unop.hom).homEquiv _ _).injective; rw [aH]
   generalize γ.app a₁ ((l P).hom.app a₁ n) = V at d0 ⊢
   generalize γ.app a₂ ((l P).hom.app a₂ ((d P.1).map m.unop ≫ n)) = q2 at d0 ⊢
   generalize (d P.1).map m.unop = dm at hm0 ⊢; clear fn hP hdm l A γ n
   have hv1 : (b a₁.unop.hom).homEquiv _ _
    (((b a₁.unop.hom).homEquiv (T a₁.unop.1.1).2 ((F.pullback f).obj Q.2)).symm
     (V.1.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2) V.2) ≫
      (F.pullbackComp a₁.unop.hom f).inv.app Q.2)) =
    V.1.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2) V.2) ≫
     (F.pullbackComp a₁.unop.hom f).inv.app Q.2 := aH _ _
   generalize ((b a₁.unop.hom).homEquiv (T a₁.unop.1.1).2 ((F.pullback f).obj Q.2)).symm
    (V.1.2 ≫ eqToHom (bq (fun k => (F.pullback k).obj Q.2) V.2) ≫
     (F.pullbackComp a₁.unop.hom f).inv.app Q.2) = v₁ at hv1 ⊢
   exact (fp1 F (aa m.unop) V.2 q2.2 (bq cC d0) (fd d0)
    (((b a₁.unop.hom).homEquiv_unit _ _ v₁).symm.trans hv1)).trans
    ((bq (· ≫ _) hm0.symm).trans ((b a₂.unop.hom).homEquiv_naturality_right dm v₁).symm)
  have k9 : y.Faithful := ⟨fun {P Q} {θ1 j6} h => by
   have hb : θ1.1 = j6.1 := bq cb h; refine fa hb ?_
   rcases θ1 with ⟨b₁, f1⟩; rcases j6 with ⟨b₂, f2⟩; dsimp at hb h ⊢; subst hb; rw [bm, av]
   have _ := t P.1; apply (fe (d P.1)).map_injective
   refine aj (funext fun a => cN.{u} (fun n => ?_))
   have hc' : (y.map ⟨b₁, f1⟩).2.app a ((l P).hom.app a n) =
    (y.map ⟨b₁, f2⟩).2.app a ((l P).hom.app a n) :=
    ac (ak (fk h) a) ((l P).hom.app a n)
   have m3 := fd (bq Subtype.val hc')
   have h1 := ((av _).symm.trans (bq (_ ≫ ·) (bm _ _).symm)).trans m3; rw [A P a n] at h1
   have h1' : (b a.unop.hom).homEquiv _ P.2 n ≫ (F.pullback a.unop.hom).map f1 ≫
    (F.pullbackComp a.unop.hom b₁).hom.app Q.2 =
    (b a.unop.hom).homEquiv _ P.2 n ≫ (F.pullback a.unop.hom).map f2 ≫
     (F.pullbackComp a.unop.hom b₁).hom.app Q.2 := h1
   have h2 := (cancel_mono ((F.pullbackComp a.unop.hom b₁).hom.app Q.2)).1
    ((aw ((b a.unop.hom).homEquiv _ P.2 n) ((F.pullback a.unop.hom).map f1) _).trans
     (h1'.trans (aw ((b a.unop.hom).homEquiv _ P.2 n) ((F.pullback a.unop.hom).map f2) _).symm))
   exact ((b a.unop.hom).homEquiv _ _).injective
    (((b a.unop.hom).homEquiv_naturality_right n f1).trans
     (h2.trans ((b a.unop.hom).homEquiv_naturality_right n f2).symm))⟩
  have m1 : y.Full := ⟨fun {P Q} ⟨ψb, ψf⟩ => by
   clear a1 f0 E x o B k9; have _ := t P.1
   obtain ⟨τ, l2⟩ := z ψb ψf; clear z t; obtain ⟨α, g3⟩ := (fe (d P.1)).map_surjective τ
   refine ⟨⟨ψb, α⟩, bq (PresheafGrothendieck.Hom.mk ψb)
    (aj (funext fun a => cN.{u} fun q => bt ?_))⟩
   let n := (l P).inv.app a q; have g0 : (l P).hom.app a n = q := ac ((l P).inv_hom_id_app a) q
   let x0 : (y.obj P).2.obj a := ⟨⟨a.unop.hom, (b a.unop.hom).homEquiv (T a.unop.1.1).2 P.2 n⟩, rfl⟩
   have j7 : (l P).hom.app a n = x0 := A P a n
   have k7 : n ≫ α = ((b a.unop.hom).homEquiv _ _).symm ((ψf.app a x0).1.2 ≫
     eqToHom (bq (fun k => (F.pullback k).obj Q.2) (ψf.app a x0).2) ≫
     (F.pullbackComp a.unop.hom ψb).inv.app Q.2) :=
    j7 ▸ (ac (ak g3 a) n).trans (l2 a n)
   have l3 : a.unop.hom ≫ ψb = (ψf.app a x0).1.1 := (ψf.app a x0).2.symm
   have j8 : (⟨x0.1 ≫ ⟨ψb, α⟩, rfl⟩ :
    { w : T a.unop.1.1 ⟶ Q // w.1 = a.unop.hom ≫ ψb }).1 = (ψf.app a x0).1 :=
    have j5 : (b a.unop.hom).homEquiv _ P.2 n ≫ (F.pullback a.unop.hom).map α =
     (b a.unop.hom).homEquiv _ _ (n ≫ α) :=
     ((b a.unop.hom).homEquiv_naturality_right n α).symm
    fa l3 ((bq (· ≫ _) ((aw ((b a.unop.hom).homEquiv _ P.2 n) ((F.pullback a.unop.hom).map α)
      _).symm.trans (bq (· ≫ _) ((j5.trans (bq _ k7)).trans (aH _ _))))).trans
     ((aw _ _ _).trans (fp0 F a.unop.hom ψb _ (ψf.app a x0).2 (ψf.app a x0).1.2)))
   rw [← g0, j7]
   exact j8⟩
  have m2 : y.EssSurj := ⟨fun S => by
   have _ := t S.1; let M : F.Fiber S.1 := (fe (d S.1)).objPreimage S.2
   let ε : (fe (d S.1)).obj M ≅ S.2 := (fe (d S.1)).objObjPreimageIso S.2
   exact ⟨⟨S.1, M⟩, ⟨dt (bF S.1) (((l ⟨S.1, M⟩).symm ≪≫ ε) ≪≫ bp (bq
      (fun ρ : (cg π).obj S.1 ⟶ (cg π).obj S.1 =>
       ρ.toFunctor.op ⋙ S.2)
      (zI (cg π) S.1).symm))⟩⟩⟩
  have h7 : y.IsEquivalence := { faithful := k9, full := m1, essSurj := m2 }
  exact ⟨I, bj, π, f0, ⟨@Functor.asEquivalence _ _ _ _ y h7, ⟨bF _⟩⟩,
   fun X => ⟨@Functor.asEquivalence _ _ _ _ (fe (d X)) (t X)⟩⟩
 refine ⟨⟨fun h => let ⟨I, hI, π, hic, hΦ, _⟩ := e1 h; ⟨I, hI, π, hic, hΦ⟩, ?_⟩,
  fun h X => let ⟨_, _, π, _, _, hf⟩ := e1 h; ⟨_, bj, hf X⟩⟩
 rintro ⟨I, _, π, _, Φ, _⟩; obtain ⟨l0, _⟩ := collage_presheaf_fibredEquivalence C π
 exact ⟨cf C π, bj, ⟨Φ.trans l0⟩⟩

/-- A retractive `u`-small set over `X : Type u`: a type `carrier : Type u` with a retraction
`proj : carrier → X` and a distinguished section `sec : X → carrier`. -/
structure RetractiveOver (X : Type u) : Type (u + 1) where
  carrier : Type u
  proj : carrier → X
  sec : X → carrier
  sec_proj : ∀ x : X, proj (sec x) = x

/-- A morphism of retractive sets over `X`: a map commuting with both `proj` and `sec`. -/
structure RetractiveOver.Hom {X : Type u} (M N : RetractiveOver X) : Type u where
  val : M.carrier → N.carrier
  proj_comp : ∀ m : M.carrier, N.proj (val m) = M.proj m
  sec_comp : ∀ x : X, val (M.sec x) = N.sec x
private lemma fq {X : Type u} {M N : RetractiveOver X}
 {f g : RetractiveOver.Hom M N} (h : ∀ m : M.carrier, f.val m = g.val m) : f = g :=
 by cases f; cases g; cases funext h; rfl

/-- Category structure on `RetractiveOver X`. -/
instance instCategoryRetractiveOver (X : Type u) : Category.{u} (RetractiveOver X) where
  Hom := RetractiveOver.Hom
  id M := ⟨id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨fun m ↦ g.val (f.val m),
    fun m ↦ (g.proj_comp (f.val m)).trans (f.proj_comp m),
    fun x ↦ (congrArg g.val (f.sec_comp x)).trans (g.sec_comp x)⟩

/-- The cloven indexed category of retractive `u`-small sets over `Type u`. -/
def retractiveIndexedCategory : ClovenIndexedCategory.{u, u + 1, u + 1} (Type u) :=
  let hExt : ∀ {X : Type u} {M N : RetractiveOver X} {f g : M ⟶ N},
      (∀ m : M.carrier, f.val m = g.val m) → f = g := fun {X M N f g} h ↦
    RetractiveOver.Hom.casesOn (motive := fun f' ↦ f'.val = g.val → f' = g) f
      (fun u hu₁ hu₂ ↦ RetractiveOver.Hom.casesOn
        (motive := fun g' ↦ u = g'.val → RetractiveOver.Hom.mk u hu₁ hu₂ = g') g
        (fun v hv₁ hv₂ huv ↦ Eq.rec (motive := fun (w : M.carrier → N.carrier) (_ : u = w) ↦
            ∀ (hw₁ : ∀ m, N.proj (w m) = M.proj m) (hw₂ : ∀ x, w (M.sec x) = N.sec x),
              RetractiveOver.Hom.mk u hu₁ hu₂ = RetractiveOver.Hom.mk w hw₁ hw₂)
          (fun _ _ ↦ rfl) huv hv₁ hv₂)) (funext h)
  { Fiber := RetractiveOver
    pullback := fun {X Y} f ↦
      { obj := fun M ↦
          { carrier := { p : X × M.carrier // M.proj p.2 = f p.1 }
            proj := fun p ↦ p.1.1
            sec := fun x ↦ ⟨(x, M.sec (f x)), M.sec_proj (f x)⟩
            sec_proj := fun _ ↦ rfl }
        map := fun α ↦
          { val := fun p ↦ ⟨(p.1.1, α.val p.1.2), (α.proj_comp p.1.2).trans p.2⟩
            proj_comp := fun _ ↦ rfl
            sec_comp := fun x ↦ Subtype.ext (Prod.ext rfl (α.sec_comp (f x))) } }
    pullbackId := fun X ↦ NatIso.ofComponents
      (fun M ↦
        { hom := RetractiveOver.Hom.mk (fun m ↦ ⟨(M.proj m, m), rfl⟩) (fun _ ↦ rfl)
            (fun x ↦ Subtype.ext (Prod.ext (M.sec_proj x) rfl))
          inv := RetractiveOver.Hom.mk (fun p ↦ p.1.2) (fun p ↦ p.2) (fun _ ↦ rfl)
          hom_inv_id := rfl
          inv_hom_id := hExt fun p ↦ Subtype.ext (Prod.ext p.2 rfl) })
      (fun α ↦ hExt fun m ↦ Subtype.ext (Prod.ext (α.proj_comp m) rfl))
    pullbackComp := fun {X Y Z} f g ↦ NatIso.ofComponents
      (fun M ↦
        { hom := RetractiveOver.Hom.mk
            (fun p : { r : X × { q : Y × M.carrier // M.proj q.2 = g q.1 } // r.2.1.1 = f r.1 } ↦
              ⟨(p.1.1, p.1.2.1.2), p.1.2.2.trans (congrArg g p.2)⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          inv := RetractiveOver.Hom.mk
            (fun q : { s : X × M.carrier // M.proj s.2 = g (f s.1) } ↦
              ⟨(q.1.1, ⟨(f q.1.1, q.1.2), q.2⟩), rfl⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          hom_inv_id := hExt fun p :
              { r : X × { q : Y × M.carrier // M.proj q.2 = g q.1 } // r.2.1.1 = f r.1 } ↦
            Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.2.symm rfl)))
          inv_hom_id := rfl })
      (fun _ ↦ hExt fun _ ↦ rfl)
    left_unitality := fun ⦃_ _⦄ _ _ ↦ hExt fun _ ↦ rfl
    right_unitality := fun ⦃_ _⦄ _ _ ↦ hExt fun _ ↦ rfl
    associativity := fun ⦃_ _ _ _⦄ _ _ _ _ ↦ hExt fun _ ↦ rfl }

private abbrev cE := @RetractiveOver
private inductive fr : Type u
 | base : fr
 | total : fr
private inductive fs : fr.{u} → fr.{u} → Type u
 | idBase : fs .base .base
 | pr : fs .base .total
 | sc : fs .total .base
 | idTotal : fs .total .total
 | idem : fs .total .total
private def ft {x y z : fr.{u}} : fs x y → fs y z → fs x z
 | .idBase, g => g
 | .pr, .sc => .idBase
 | .pr, .idTotal => .pr
 | .pr, .idem => .pr
 | .sc, .idBase => .sc
 | .sc, .pr => .idem
 | .idTotal, g => g
 | .idem, .sc => .sc
 | .idem, .idTotal => .idem
 | .idem, .idem => .idem
private instance fu : ar fr.{u} where
 Hom := fs
 id
  | .base => .idBase
  | .total => .idTotal
 comp := ft
 id_comp {x y} f := by cases f <;> rfl
 comp_id {x y} f := by cases f <;> rfl
 assoc {w x y z} f g h := by cases f <;> cases g <;> cases h <;> rfl
private inductive fv {X Y : Type u} (f : X ⟶ Y) (N : cE X) : Y ⊕ N.carrier → Y ⊕ N.carrier → Prop
 | glue (x : X) : fv f N (Sum.inl (f x)) (Sum.inr (N.sec x))
private inductive fw {X : Type u} {J : Type u} [ar J] (M : J ⥤ cE X) :
 X ⊕ ((j : J) × (M.obj j).carrier) → X ⊕ ((j : J) × (M.obj j).carrier) → Prop
 | sec (j : J) (x : X) : fw M (Sum.inl x) (Sum.inr ⟨j, (M.obj j).sec x⟩)
 | map {j₁ a : J} (w : j₁ ⟶ a) (m : (M.obj j₁).carrier) :
  fw M (Sum.inr ⟨j₁, m⟩) (Sum.inr ⟨a, (M.map w).val m⟩)

/-- **Theorem 4(3)** (Sharpness of strict initiality in Theorem 4(2)). -/
theorem retractiveIndexedCategory_strictInitial_sharp :
    let F := retractiveIndexedCategory.{u}
    (∀ X : Type u,
      HasLimitsOfSize.{u, u} (F.Fiber X) ∧
        HasColimitsOfSize.{u, u} (F.Fiber X)) ∧
    (∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
      (F.pullback f).IsRightAdjoint ∧ (F.pullback f).IsLeftAdjoint ∧
        PreservesColimitsOfSize.{u, u} (F.pullback f)) ∧
    IsPresheafCategory.{u} (IndexedGrothendieck F) ∧
    (∀ X : Type u, Nonempty X → ¬ IsPresheafCategory.{u} (F.Fiber X)) := by
 let F := retractiveIndexedCategory.{u}
 refine ⟨fun X => ⟨?_, ?_⟩, fun {X Y} f => ?_, ?_, fun X ⟨x0⟩ hP => ?_⟩
 · change HasLimitsOfSize.{u, u} (cE X); refine ⟨fun {J _} => ⟨fun M => ⟨⟨?_, ?_⟩⟩⟩⟩
   · exact
      { pt :=
         { carrier :=
           { p : X × (∀ j : J, (M.obj j).carrier) // (∀ j, (M.obj j).proj (p.2 j) = p.1) ∧
              ∀ ⦃j₁ j2 : J⦄ (w : j₁ ⟶ j2), (M.map w).val (p.2 j₁) = p.2 j2 }
           proj := fun p => p.1.1
           sec := fun x => ⟨(x, fun j => (M.obj j).sec x),
             fun j => (M.obj j).sec_proj x, fun _ _ w => (M.map w).sec_comp x⟩
           sec_proj := fun _ => rfl }
        π :=
         { app := fun j => ⟨fun p => p.1.2 j, fun p => p.2.1 j, fun _ => rfl⟩
           naturality := fun {_ _} w => fq fun p => (p.2.2 w).symm } }
   · exact
      { lift := fun s =>
         { val := fun m => ⟨(s.pt.proj m, fun j => (s.π.app j).val m),
            fun j => (s.π.app j).proj_comp m,
            fun _ _ w => bq (fun h : s.pt ⟶ _ => h.val m) (s.w w)⟩
           proj_comp := fun _ => rfl
           sec_comp := fun x => bt (bv (s.pt.sec_proj x) (funext fun j => (s.π.app j).sec_comp x)) }
        fac := fun _ _ => rfl
        uniq := fun s m hm => fq fun a => bt (bv
         (m.proj_comp a) (funext fun j => bq (fun h : s.pt ⟶ _ => h.val a) (hm j))) }
 · change HasColimitsOfSize.{u, u} (cE X); refine ⟨fun {J _} => ⟨fun M => ⟨⟨?_, ?_⟩⟩⟩⟩
   · exact
      { pt :=
         { carrier := Quot (fw M)
           proj := Quot.lift (bP id fun p => (M.obj p.1).proj p.2) (by
            rintro _ _ (⟨j, x⟩ | ⟨w, m⟩)
            · exact ((M.obj j).sec_proj x).symm
            · exact ((M.map w).proj_comp m).symm)
           sec := fun x => Quot.mk _ (Sum.inl x), sec_proj := fun _ => rfl }
        ι :=
         { app := fun j => ⟨fun m => Quot.mk _ (Sum.inr ⟨j, m⟩), fun _ => rfl,
            fun x => (bz (fw.sec j x)).symm⟩
           naturality := fun {_ _} w => fq fun m =>
            (bz (fw.map w m)).symm } }
   · exact
      { desc := fun s =>
         { val := Quot.lift (bP s.pt.sec fun p => (s.ι.app p.1).val p.2) (by
            rintro _ _ (⟨j, x⟩ | ⟨w, m⟩)
            · exact ((s.ι.app j).sec_comp x).symm
            · exact (bq (fun h : _ ⟶ s.pt => h.val m) (s.w w)).symm)
           proj_comp := Quot.ind (by
            rintro (x | ⟨j, m⟩)
            · exact s.pt.sec_proj x
            · exact (s.ι.app j).proj_comp m)
           sec_comp := fun _ => rfl }
        fac := fun _ _ => rfl
        uniq := fun s m hm => fq (Quot.ind (by
         rintro (x | ⟨j, a⟩)
         · exact m.sec_comp x
         · exact bq (fun h : _ ⟶ s.pt => h.val a) (hm j))) }
 · let z : cE X ⥤ cE Y :=
    { obj := fun N =>
       { carrier := Quot (fv f N)
         proj := Quot.lift (bP id fun n => f (N.proj n)) (by
          rintro _ _ ⟨x⟩; exact bq f (N.sec_proj x).symm)
         sec := fun y => Quot.mk _ (Sum.inl y), sec_proj := fun _ => rfl }
      map := fun b =>
       { val := Quot.lift (bP (fun y => Quot.mk _ (Sum.inl y))
          fun n => Quot.mk _ (Sum.inr (b.val n))) (by
           rintro _ _ ⟨x⟩
           exact (bz (fv.glue x)).trans (bq (fun m => Quot.mk _ (Sum.inr m)) (b.sec_comp x).symm))
         proj_comp := Quot.ind (by
          rintro (y | n)
          · rfl
          · exact bq f (b.proj_comp n))
         sec_comp := fun _ => rfl }
      map_id := fun _ => fq (Quot.ind (by rintro (_ | _) <;> rfl))
      map_comp := fun _ _ => fq (Quot.ind (by rintro (_ | _) <;> rfl)) }
   have D : z ⊣ F.pullback f := aK
    { homEquiv := fun N M =>
       { toFun := fun b =>
          { val := fun n : N.carrier =>
             (⟨(N.proj n, b.val (Quot.mk _ (Sum.inr n))), b.proj_comp (Quot.mk _ (Sum.inr n))⟩ :
              { p : X × M.carrier // M.proj p.2 = f p.1 })
            proj_comp := fun _ => rfl
            sec_comp := fun x => bt (bv (N.sec_proj x) ((bq b.val (bz (fv.glue x)).symm).trans
               (b.sec_comp (f x)))) }
         invFun := fun d =>
          { val := Quot.lift (bP M.sec fun n =>
              (d.val n : { p : X × M.carrier // M.proj p.2 = f p.1 }).1.2)
             (by
              rintro _ _ ⟨x⟩
              exact (bq (fun p : { q : X × M.carrier // M.proj q.2 = f q.1 } => p.1.2)
               (d.sec_comp x)).symm)
            proj_comp := Quot.ind (by
             rintro (y | n)
             · exact M.sec_proj y
             · exact (d.val n : { p : X × M.carrier // M.proj p.2 = f p.1 }).2.trans
                (bq f (d.proj_comp n)))
            sec_comp := fun _ => rfl }
         left_inv := fun b => fq (Quot.ind (by
          rintro (y | n)
          · exact (b.sec_comp y).symm
          · rfl))
         right_inv := fun d => fq fun n =>
          bt (bv (d.proj_comp n).symm rfl) }
      homEquiv_naturality_left_symm := fun _ _ =>
       fq (Quot.ind (by rintro (_ | _) <;> rfl))
      homEquiv_naturality_right := fun _ _ => fq fun _ => rfl }
   let c : cE X ⥤ cE Y :=
    { obj := fun N =>
       { carrier := (y : Y) ×
         { s : ∀ x : X, f x = y → N.carrier // ∀ (x : X) (h : f x = y), N.proj (s x h) = x }
         proj := fun p => p.1, sec := fun y => ⟨y, fun x _ => N.sec x, fun x _ => N.sec_proj x⟩
         sec_proj := fun _ => rfl }
      map := fun b =>
       { val := fun p => ⟨p.1, fun x h => b.val (p.2.1 x h),
          fun x h => (b.proj_comp (p.2.1 x h)).trans (p.2.2 x h)⟩
         proj_comp := fun _ => rfl
         sec_comp := fun y => bu rfl (bw (bt (funext fun x => funext fun _ => b.sec_comp x))) } }
   have i : F.pullback f ⊣ c := aK
    { homEquiv := fun M N =>
       { toFun := fun b =>
          { val := fun m => ⟨M.proj m, fun x h => b.val ⟨(x, m), h.symm⟩,
             fun x h => b.proj_comp ⟨(x, m), h.symm⟩⟩
            proj_comp := fun _ => rfl
            sec_comp := fun y => by
             refine bu (M.sec_proj y) ?_
             have C : ∀ (W : Y) (hy : W = y) (s : ∀ x : X, f x = W → N.carrier)
              (hs : ∀ x h, N.proj (s x h) = x),
              (∀ x (h : f x = W), s x h = N.sec x) →
              HEq (⟨s, hs⟩ :
               { t : ∀ x, f x = W → N.carrier //
               ∀ x h, N.proj (t x h) = x })
               (⟨fun x _ => N.sec x, fun x _ => N.sec_proj x⟩ :
                 { t : ∀ x, f x = y → N.carrier // ∀ x h, N.proj (t x h) = x }) := by
              rintro _ rfl s hs a0; exact bw (bt (funext fun x => funext fun h => a0 x h))
             refine C (M.proj (M.sec y)) (M.sec_proj y) _ _ fun x h => ?_
             have hy : y = f x := ((M.sec_proj y).symm.trans h.symm); subst hy
             exact b.sec_comp x }
         invFun := fun d =>
          { val := fun p => (d.val p.1.2).2.1 p.1.1 ((d.proj_comp p.1.2).trans p.2).symm
            proj_comp := fun p => (d.val p.1.2).2.2 p.1.1 _
            sec_comp := fun x => by
             have S := d.sec_comp (f x)
             have Q : ∀ (q : (c.obj N).carrier) (T : q = (c.obj N).sec (f x))
              (L : f x = q.1), q.2.1 x L = N.sec x := by
              rintro _ rfl _; rfl
             exact Q (d.val (M.sec (f x))) S _ }
         left_inv := fun b => fq fun ⟨⟨x, m⟩, h⟩ => rfl
         right_inv := fun d => fq fun m => by
          have B : ∀ (q : (c.obj N).carrier) (T : q.1 = M.proj m),
           (⟨M.proj m, ⟨fun x L => q.2.1 x (L.trans T.symm),
            fun x L => q.2.2 x (L.trans T.symm)⟩⟩ : (c.obj N).carrier) = q := by
           rintro ⟨y, s, hs⟩ (T : y = M.proj m); cases T; rfl
          exact B (d.val m) (d.proj_comp m) }
      homEquiv_naturality_left_symm := fun _ _ => fq fun _ => rfl
      homEquiv_naturality_right := fun _ _ => fq fun _ => rfl }
   exact ⟨⟨z, ⟨D⟩⟩, ⟨c, ⟨i⟩⟩, i.leftAdjoint_preservesColimits⟩
 · let A : cD F ⥤ (fr.{u}ᵒᵖ ⥤ Type u) :=
    { obj := fun P =>
       { obj := fun k =>
          match k.unop with
          | .base => P.1
          | .total => P.2.carrier
         map := fun {r o} m =>
          match r, o, m with
          | ⟨.base⟩, ⟨.base⟩, ⟨.idBase⟩ => 𝟙 P.1
          | ⟨.total⟩, ⟨.base⟩, ⟨.pr⟩ => am P.2.proj
          | ⟨.base⟩, ⟨.total⟩, ⟨.sc⟩ => am P.2.sec
          | ⟨.total⟩, ⟨.total⟩, ⟨.idTotal⟩ => 𝟙 P.2.carrier
          | ⟨.total⟩, ⟨.total⟩, ⟨.idem⟩ => am fun e => P.2.sec (P.2.proj e)
         map_id := fun k => by rcases k with ⟨_ | _⟩ <;> rfl
         map_comp := fun {r o k3} m₁ m₂ => by
          rcases r with ⟨r⟩; rcases o with ⟨o⟩; rcases k3 with ⟨k3⟩
          rcases m₁ with ⟨m₁⟩; rcases m₂ with ⟨m₂⟩
          cases m₁ <;> cases m₂ <;> first
            | rfl
            | exact cN.{u} (fun a : P.1 => (P.2.sec_proj a).symm)
            | exact cN.{u} (fun a : P.2.carrier => (P.2.sec_proj (P.2.proj a)).symm)
            | exact cN.{u} (fun a : P.1 => bq P.2.sec (P.2.sec_proj a).symm)
            | exact cN.{u} (fun a : P.2.carrier => bq P.2.sec (P.2.sec_proj (P.2.proj a)).symm) }
      map := fun {P₁ P₂} φ =>
       { app := fun k =>
          match k with
          | ⟨.base⟩ => φ.1
          | ⟨.total⟩ => am fun e => (φ.2.val e).1.2
         naturality := fun {r o} m => by
          rcases r with ⟨r⟩; rcases o with ⟨o⟩; rcases m with ⟨m⟩; cases m
          · rfl
          · exact cN.{u} (fun e => ((φ.2.val e).2.trans (bq φ.1 (φ.2.proj_comp e))).symm)
          · exact cN.{u} (fun x => bq (fun p => p.1.2) (φ.2.sec_comp x))
          · rfl
          · exact cN.{u} (fun e : P₁.2.carrier => by
             change (φ.2.val (P₁.2.sec (P₁.2.proj e))).1.2 = P₂.2.sec (P₂.2.proj (φ.2.val e).1.2)
             rw [φ.2.sec_comp]
             exact bq P₂.2.sec ((φ.2.val e).2.trans (bq φ.1 (φ.2.proj_comp e))).symm) }
      map_id := fun P => aj (funext fun k => by rcases k with ⟨_ | _⟩ <;> rfl)
      map_comp := fun _ _ => aj (funext fun k => by rcases k with ⟨_ | _⟩ <;> rfl) }
   let l : (fr.{u}ᵒᵖ ⥤ Type u) ⥤ cD F :=
    { obj := fun R =>
       { base := R.obj (op .base)
         fiber :=
          { carrier := R.obj (op .total), proj := R.map (aM fs.pr), sec := R.map (aM fs.sc)
            sec_proj := fun x => by
             rw [← c8, ← op_comp]
             exact ac (R.map_id (op .base)) x } }
      map := fun {R1 _} b =>
       { base := b.app (op .base)
         fiber :=
          { val := fun e => ⟨(R1.map (aM fs.pr) e, b.app (op .total) e), (ac
              (b.naturality (aM fs.pr)) e).symm⟩
            proj_comp := fun _ => rfl
            sec_comp := fun x => bt (bv ((c8 R1 (aM fs.sc) (aM fs.pr) x).symm.trans
              (ac (R1.map_id (op .base)) x))
             (ac (b.naturality (aM fs.sc)) x)) } }
      map_id := fun _ => fa rfl (fq fun _ => rfl), map_comp := fun _ _ => fa rfl (fq fun _ => rfl) }
   refine ⟨fr.{u}, bj, ⟨CategoryTheory.Equivalence.mk A l (al (fun P =>
      { hom := ⟨𝟙 P.1, ⟨fun e => ⟨(P.2.proj e, e), rfl⟩, fun _ => rfl,
         fun x => bt (bv (P.2.sec_proj x) rfl)⟩⟩
        inv := ⟨𝟙 P.1, ⟨fun e => ⟨(P.2.proj e, e), rfl⟩, fun _ => rfl,
         fun x => bt (bv (P.2.sec_proj x) rfl)⟩⟩
        hom_inv_id := fa (au _) (fq fun _ => rfl)
        inv_hom_id := fa (au _) (fq fun _ => rfl) })
     (fun {P₁ P₂} φ => fa ((au φ.1).trans (av φ.1).symm)
      (fq fun e => bt (bv (φ.2.proj_comp e) rfl))))
    (al (fun R => al (fun k => match k with | ⟨.base⟩ => bF _ | ⟨.total⟩ => bF _) (fun {r o} m => by
       rcases r with ⟨r⟩; rcases o with ⟨o⟩; rcases m with ⟨m⟩; cases m
       · exact cN.{u} (fun a => (ac (zI R _) a).symm)
       · exact cN.{u} (fun _ => rfl)
       · exact cN.{u} (fun _ => rfl)
       · exact cN.{u} (fun a => (ac (zI R _) a).symm)
       · refine cN.{u} (fun e => ?_)
         change R.map (aM fs.sc) (R.map (aM fs.pr) e) = R.map (aM fs.idem) e
         rw [← c8, ← op_comp]; rfl))
     (fun _ => aj (funext fun k => by rcases k with ⟨_ | _⟩ <;> rfl)))⟩⟩
 · obtain ⟨K, _, ⟨V⟩⟩ := hP; let Z : cE X := ⟨X, id, id, fun _ => rfl⟩
   have a2 : IsInitial Z := IsInitial.ofUniqueHom (fun M => ⟨M.sec, M.sec_proj, fun _ => rfl⟩)
    (fun M f => fq fun x => f.sec_comp x)
   have a1 : IsTerminal Z := IsTerminal.ofUniqueHom (fun M => ⟨M.proj, fun _ => rfl, M.sec_proj⟩)
    (fun M f => fq fun m => f.proj_comp m)
   let Φ' : cE X ≌ (Kᵒᵖ ⥤ Type u) := V
   have b1 : IsInitial (Φ'.1.obj Z) := IsInitial.isInitialObj Φ'.1 Z a2
   have a3 : IsTerminal (Φ'.1.obj Z) := IsTerminal.isTerminalObj Φ'.1 Z a1
   have U : IsInitial ((ai Kᵒᵖ).obj PEmpty.{u + 1}) := IsInitial.ofUniqueHom (fun _ =>
      { app := fun _ => am fun e => bA e
        naturality := fun {_ _} _ => cN.{u} (fun e => bA e) })
     (fun _ _ => aj (funext fun _ => cN.{u} (fun e => bA e)))
   have E : IsTerminal ((ai Kᵒᵖ).obj PUnit.{u + 1}) := IsTerminal.ofUniqueHom
     (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
     (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
   let H : (ai Kᵒᵖ).obj PUnit.{u + 1} ≅ (ai Kᵒᵖ).obj PEmpty.{u + 1} :=
    (E.uniqueUpToIso a3) ≪≫ (b1.uniqueUpToIso U)
   have G : ∀ k : Kᵒᵖ, False := fun k => bA (H.hom.app k ⟨⟩)
   let M : cE X :=
    { carrier := X ⊕ PUnit, proj := bP id fun _ => x0, sec := Sum.inl, sec_proj := fun _ => rfl }
   let g1 : M ⟶ M := 𝟙 M
   let g2 : M ⟶ M :=
    { val := bP Sum.inl fun _ => Sum.inl x0
      proj_comp := fun m => by cases m <;> rfl
      sec_comp := fun _ => rfl }
   have b2 : g1 = g2 := V.1.map_injective (show V.1.map g1 = V.1.map g2 from
     aj (funext fun k => bC (G k)))
   have := bq (fun g : M ⟶ M => g.val (Sum.inr ⟨⟩)) b2
   cases this

private def fx {C : Type u} [ar C] (X₀ : Cᵒᵖ ⥤ Type u) :
 Over X₀ ⥤ (X₀.Elements ⥤ Type u) :=
 { obj := fun U =>
    { obj := fun z => { y : U.1.obj z.1 // U.hom.app z.1 y = z.2 }
      map := fun m => am fun y => ⟨U.1.map m.1 y.1, by
       have b := ac (U.hom.naturality m.1) y.1
       change U.hom.app _ (U.1.map m.1 y.1) = X₀.map m.1 (U.hom.app _ y.1) at b
       rw [b, y.2, m.2]⟩
      map_id := fun z => cN.{u} (fun y => bt (ac (U.1.map_id z.1) y.1))
      map_comp := fun {_ _ _} m₁ m₂ => cN.{u} (fun y => bt (c8 U.1 m₁.1 m₂.1 y.1)) }
   map := fun a =>
    { app := fun z => am fun y => ⟨a.1.app z.1 y.1, (ac (ak (aE a) z.1) y.1).trans y.2⟩
      naturality := fun {_ _} m => cN.{u} (fun y => bt (by
       exact ac (a.1.naturality m.1) y.1)) } }
private def fy {C : Type u} [ar C] (X₀ : Cᵒᵖ ⥤ Type u) : (X₀.Elements ⥤ Type u) ⥤ Over X₀ :=
 { obj := fun R => Over.mk (
     { app := fun c => am fun p : (x : X₀.obj c) × R.obj (ag X₀ c x) => p.1
       naturality := fun {_ _} _ => rfl } :
     (
       { obj := fun c => (x : X₀.obj c) × R.obj (ag X₀ c x)
         map := fun {c₁ c₂} m => am fun p =>
          ⟨X₀.map m p.1, R.map (aA (ag X₀ c₁ p.1) (ag X₀ c₂ (X₀.map m p.1)) m rfl) p.2⟩
         map_id := fun c => cN.{u} (fun ⟨x, r⟩ => by
          have e : X₀.map (𝟙 c) x = x := ac (zI X₀ c) x; refine bu e ?_
          have a : ∀ (b : X₀.obj c) (_ : b = x) (d : X₀.map (𝟙 c) x = b), HEq (R.map (aA (ag X₀ c x)
            (ag X₀ c b) (𝟙 c) d) r) r := by
           rintro b i d; subst b; have g : aA (ag X₀ c x) (ag X₀ c x) (𝟙 c) d = 𝟙 _ := Functor.Elements.hom_ext rfl
           exact bw ((bq (fun u => R.map u r) g).trans (ac (zI R _) r))
          exact a _ e rfl)
         map_comp := fun {c₁ c₂ c3} m₁ m₂ => cN.{u} (fun ⟨x, r⟩ => by
          have e : X₀.map (m₁ ≫ m₂) x = X₀.map m₂ (X₀.map m₁ x) := c8 X₀ m₁ m₂ x; refine bu e ?_
          let u₁ := aA (ag X₀ c₁ x)
           (ag X₀ c₂ (X₀.map m₁ x)) m₁ rfl
          let u₂ := aA (ag X₀ c₂ (X₀.map m₁ x))
           (ag X₀ c3 (X₀.map m₂ (X₀.map m₁ x))) m₂ rfl
          have a : ∀ (b : X₀.obj c3) (_ : b = X₀.map m₂ (X₀.map m₁ x)) (d : X₀.map (m₁ ≫ m₂) x = b),
           HEq (R.map (aA (ag X₀ c₁ x) (ag X₀ c3 b) (m₁ ≫ m₂) d) r) (R.map u₂ (R.map u₁ r)) := by
           rintro _ rfl d; have j : aA (ag X₀ c₁ x) (ag X₀ c3 _) (m₁ ≫ m₂) d = u₁ ≫ u₂ := Functor.Elements.hom_ext rfl
           exact bw ((bq (fun u => R.map u r) j).trans (c8 R u₁ u₂ r))
          exact a _ e rfl) } : Cᵒᵖ ⥤ Type u) ⟶ X₀)
   map := fun h => aD
    { app := fun c => am fun p => ⟨p.1, h.app _ p.2⟩
      naturality := fun {_ _} _ => cN.{u} (fun ⟨_, r⟩ => bu rfl (bw (by
       exact ac (h.naturality _) r))) } rfl }
private def fz {C : Type u} [ar C] (X₀ : Cᵒᵖ ⥤ Type u) :
 Over X₀ ≌ (X₀.Elements ⥤ Type u) :=
 CategoryTheory.Equivalence.mk (fx X₀) (fy X₀) (al (fun U : Over X₀ =>
    let g : ∀ c, U.1.obj c → X₀.obj c := fun c => ConcreteCategory.hom (U.hom.app c)
    Over.isoMk (al (fun c => aJ (
        { toFun := fun y => ⟨g c y, ⟨y, rfl⟩⟩, invFun := fun p => p.2.1, left_inv := fun _ => rfl
          right_inv := fun ⟨_, ⟨_, j⟩⟩ => by subst j; rfl } :
        U.1.obj c ≃ (x : X₀.obj c) × { w : U.1.obj c // g c w = x }))
      (fun {c₁ c₂} m => cN.{u} (fun y : U.1.obj c₁ => by
       let e : U.1.obj c₂ := ConcreteCategory.hom (U.1.map m) y
       have l : g c₂ e = X₀.map m (g c₁ y) := ac (U.hom.naturality m) y
       change (⟨g c₂ e, ⟨e, rfl⟩⟩ : (x : X₀.obj c₂) × { w : U.1.obj c₂ // g c₂ w = x }) =
        ⟨X₀.map m (g c₁ y), ⟨e, l⟩⟩
       refine bu l ?_
       have a : ∀ (b : X₀.obj c₂) (_ : b = X₀.map m (g c₁ y)) (j : g c₂ e = b),
        HEq (⟨e, j⟩ : { w : U.1.obj c₂ // g c₂ w = b })
         (⟨e, l⟩ : { w : U.1.obj c₂ // g c₂ w = X₀.map m (g c₁ y) }) := by
        rintro _ rfl _; rfl
       exact a _ l rfl))) rfl)
   (fun {n i : Over X₀} (B : n ⟶ i) =>
    aC (aj (funext fun c => cN.{u} (fun y : n.1.obj c => by
     let A : n.1.obj c → X₀.obj c := ConcreteCategory.hom (n.hom.app c)
     let h : i.1.obj c → X₀.obj c := ConcreteCategory.hom (i.hom.app c)
     let d : i.1.obj c := ConcreteCategory.hom (B.1.app c) y
     have hw : h d = A y := ac (ak (aE B) c) y
     change (⟨h d, ⟨d, rfl⟩⟩ : (x : X₀.obj c) × { w : i.1.obj c // h w = x }) = ⟨A y, ⟨d, hw⟩⟩
     refine bu hw ?_
     have a : ∀ (b : X₀.obj c) (j : h d = b), HEq (⟨d, rfl⟩ : { w : i.1.obj c // h w = h d })
       (⟨d, j⟩ : { w : i.1.obj c // h w = b }) := by
      rintro _ rfl; rfl
     exact a (A y) hw)))))
  (al (fun R => al (fun z => aJ
     { toFun := fun p => R.map (eqToHom (bq (ag X₀ z.1) p.2)) p.1.2
       invFun := fun r => ⟨⟨z.2, r⟩, rfl⟩
       left_inv := fun ⟨⟨x, r⟩, (k : x = z.2)⟩ => bt (by
        cases k
        exact bu rfl (bw ((bq (fun u => R.map u r) (bm _ _)).trans (ac (zI R _) r))))
       right_inv := fun r =>
        (bq (fun u => R.map u r) (bm _ _)).trans (ac (zI R _) r) })
    (fun {z1 z2} m => cN.{u} (fun ⟨⟨x, r⟩, (k : x = z1.2)⟩ => by
     cases k
     have s : R.map (eqToHom (Eq.refl z1)) r = r := (bq (fun u => R.map u r) (bm _ _)).trans
       (ac (zI R _) r)
     change R.map (eqToHom _) (R.map _ r) = R.map m (R.map (eqToHom (Eq.refl z1)) r); rw [s]
     have a : ∀ (b : X₀.obj z2.1) (q : b = z2.2) (t : X₀.map m.1 z1.2 = b),
      R.map (eqToHom (bq (ag X₀ z2.1) q)) (R.map (aA (ag X₀ z1.1 z1.2)
        (ag X₀ z2.1 b) m.1 t) r) = R.map m r := by
      rintro b o t; cases o
      refine ((bq (fun u => R.map u _) (bm _ _)).trans (ac (zI R _) _)).trans ?_
      exact bq (fun u => R.map u r) (show (aA (ag X₀ z1.1 z1.2) (ag X₀ z2.1 z2.2) m.1 t :
       z1 ⟶ z2) = m from Functor.Elements.hom_ext rfl)
     exact a _ m.2 rfl)))
   (fun {R1 R2} α => aj (funext fun z =>
    cN.{u} (fun ⟨⟨x, r⟩, (k : x = z.2)⟩ => by
     cases k
     change R2.map (eqToHom (Eq.refl z)) (α.app _ r) = α.app z (R1.map (eqToHom (Eq.refl z)) r)
     rw [bm, R1.map_id, R2.map_id]; rfl))))

/-- Discrete contravariant category of elements. -/
theorem discrete_contravariant_elements_isPresheafCategory_iff
    {C : Type u} [SmallCategory C] (S : (Cᵒᵖ ⥤ Type u)ᵒᵖ ⥤ Type u) :
    IsPresheafCategory.{u} S.Elementsᵒᵖ ↔ S.IsRepresentable := by
 constructor
 · rintro ⟨K, _, ⟨l⟩⟩; let n : Kᵒᵖ ⥤ Type u := (ai Kᵒᵖ).obj PUnit
   have k : IsTerminal n := IsTerminal.ofUniqueHom (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
    (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
   let h : S.Elementsᵒᵖ := l.2.obj n
   have d : IsTerminal h := IsTerminal.ofUniqueHom
    (fun z => (l.toAdjunction.homEquiv z n) (k.from (l.1.obj z)))
    (fun z _ => (l.toAdjunction.homEquiv z n).symm.injective (k.hom_ext _ _))
   let X₀ : Cᵒᵖ ⥤ Type u := h.unop.1.unop; let e : S.obj (op X₀) := h.unop.2
   have j : S.RepresentableBy X₀ :=
    { homEquiv := fun {X} =>
       { toFun := fun f => S.map f.op e
         invFun := fun s => (d.from (op (ag S (op X) s))).unop.1.unop
         left_inv := fun f => by
          let m : (op (ag S (op X) (S.map f.op e)) : S.Elementsᵒᵖ) ⟶ h := (aA h.unop
            (ag S (op X) (S.map f.op e)) f.op rfl).op
          have q := d.hom_ext (d.from (op (ag S (op X) (S.map f.op e)))) m
          exact bq (fun u => u.unop.1.unop) q
         right_inv := fun s => (d.from (op (ag S (op X) s))).unop.2 }
      homEquiv_comp := fun f g => by
       change S.map (f ≫ g).op e = S.map f.op (S.map g.op e)
       rw [op_comp, c8] }
   exact j.isRepresentable
 · intro r; obtain ⟨X₀, ⟨a⟩⟩ := r.has_representation
   let c : S.Elementsᵒᵖ ⥤ Over X₀ :=
    { obj := fun z => Over.mk ((a.homEquiv (X := z.unop.1.unop)).symm z.unop.2)
      map := fun {z1 z2} m => aD m.unop.1.unop (a.homEquiv.injective (by
       dsimp; rw [a.homEquiv_comp, aH, aH]
       exact m.unop.2))
      map_id := fun _ => aC rfl, map_comp := fun _ _ => aC rfl }
   let b : Over X₀ ⥤ S.Elementsᵒᵖ :=
    { obj := fun U => op (ag S (op U.1) (a.homEquiv U.hom))
      map := fun {U1 U2} θ => (aA (ag S (op U2.1) (a.homEquiv U2.hom))
       (ag S (op U1.1) (a.homEquiv U1.hom))
       θ.1.op (by
        dsimp
        rw [← a.homEquiv_comp, aE θ])).op
      map_id := fun _ => aL (Functor.Elements.hom_ext rfl), map_comp := fun _ _ => aL (Functor.Elements.hom_ext rfl) }
   let p : S.Elementsᵒᵖ ≌ Over X₀ := CategoryTheory.Equivalence.mk c b (al
     (fun z => (Functor.Elements.isoMk (x := z.unop)
      (y := ag S (op z.unop.1.unop) (a.homEquiv (a.homEquiv.symm z.unop.2)))
      (bF z.unop.1) (by
       dsimp; rw [aH, S.map_id, types_id_apply])).op.symm)
     (fun _ => aL (Functor.Elements.hom_ext ((au _).trans (av _).symm))))
    (al (fun U => Over.isoMk (bF U.1) (by
      change 𝟙 U.1 ≫ U.hom = a.homEquiv.symm (a.homEquiv U.hom)
      rw [au, aI]))
     (fun _ => aC ((av _).trans (au _).symm)))
   let i : (X₀.Elements ⥤ Type u) ≌ ((X₀.Elementsᵒᵖ)ᵒᵖ ⥤ Type u) :=
    { functor :=
       { obj := fun R => { obj := fun z => R.obj z.unop.unop, map := fun m => R.map m.unop.unop }
         map := fun o => { app := fun z => o.app z.unop.unop } }
      inverse :=
       { obj := fun R => { obj := fun z => R.obj (op (op z)), map := fun m => R.map m.op.op }
         map := fun o => { app := fun z => o.app (op (op z)) } }
      unitIso := bF _, counitIso := bF _ }
   exact ⟨X₀.Elementsᵒᵖ, bj, ⟨p.trans ((fz X₀).trans i)⟩⟩

private lemma fA {A B : Cat.{u, u}} {F G : A ⟶ B} (h : F = G) {a b : A} (m : a ⟶ b) :
 tM F m = eqToHom (bq (fun c => c.toFunctor.obj a) h) ≫
  tM G m ≫ eqToHom (bq (fun c => c.toFunctor.obj b) h.symm) := by
 subst h; simp only [bm, au, av]
private lemma fB {A B : Cat.{u, u}} {F G : A ⟶ B} (h : F = G) {a b : A} (m : a ⟶ b) :
 tM F m ≫ eqToHom (bq (fun c => c.toFunctor.obj b) h) =
  eqToHom (bq (fun c => c.toFunctor.obj a) h) ≫ tM G m := by
 subst h; rw [bm, bm, av, au]
private lemma fC {A B : Cat.{u, u}} (F : A ⟶ B) {a b : A} (h : a = b) :
 tM F (eqToHom h) = eqToHom (bq (tO F) h) := by
 subst h; exact zI (tF F) a
private def fD {B : Type u₁} [Category.{u} B] {I : Type u} [ar I]
 (π : I ⥤ B) {D : B ⥤ Cat.{u, u}} (e : cg π ≅ D) :
 cl D where
 Idx := I
 arity := π
 equiv X :=
  { functor := (tF (e.hom.app X)), inverse := (tF (e.inv.app X))
    unitIso := al (fun a => bp (bq (fun b => b.toFunctor.obj a) (e.hom_inv_id_app X)).symm)
     (fun m => fB (e.hom_inv_id_app X).symm m)
    counitIso := al (fun z => bp (bq (fun b => b.toFunctor.obj z) (e.inv_hom_id_app X)))
     (fun u => fB (e.inv_hom_id_app X) u)
    functor_unitIso_comp := fun a =>
     let l := (bq (fun b => b.toFunctor.obj a) (e.hom_inv_id_app X)).symm
     let n := bq (fun b => b.toFunctor.obj (tO (e.hom.app X) a))
      (e.inv_hom_id_app X)
     (bq (· ≫ eqToHom n) (fC (e.hom.app X) l)).trans ((bl (bq (tO (e.hom.app X)) l) n).trans
       (bm _ _)) }
 mapIso {_ _} f := al (fun a => bp (bq (fun b => b.toFunctor.obj a) (e.hom.naturality f)).symm)
  (fun m => fB (e.hom.naturality f).symm m)
 mapIso_id X a :=
  have d : (CostructuredArrow.map.{u, u, u, u₁} (S := π) (𝟙 X)).obj a = a := ab
  let e0 := bq (fun i : D.obj X ⟶ D.obj X =>
   i.toFunctor.obj (tO (e.hom.app X) a)) (zI D X)
  let j := fC (e.hom.app X) d.symm
  ((bq (eqToHom e0 ≫ ·) j).trans (bl e0 (bq (tO (e.hom.app X)) d.symm))).symm
 mapIso_comp {X Y Z} f g a :=
  have c : (CostructuredArrow.map.{u, u, u, u₁} (S := π) g).obj
   ((a8 f).obj a) = (a8 (f ≫ g)).obj a :=
   CostructuredArrow.map_comp.symm
  let e0 := bq (fun i : D.obj X ⟶ D.obj Z =>
   i.toFunctor.obj (tO (e.hom.app X) a)) (zC D f g)
  let k : tO (D.map f) (tO (e.hom.app X) a) =
   tO (e.hom.app Y) ((a8 f).obj a) :=
   (bq (fun b => b.toFunctor.obj a) (e.hom.naturality f)).symm
  let h := (bq (fun b => b.toFunctor.obj ((a8 f).obj a))
   (e.hom.naturality g)).symm
  let j := fC (D.map g) k; let r := fC (e.hom.app Z) c
  let o := (bq (eqToHom h ≫ ·) r).trans
   (bl h (bq (tO (e.hom.app Z)) c))
  let p := (bs (· ≫ ·) j o).trans
   (bl (bq (tO (D.map g)) k) (h.trans (bq (tO (e.hom.app Z)) c)))
  let q := (bq (tO (D.map g)) k).trans
   (h.trans (bq (tO (e.hom.app Z)) c))
  ((bq (eqToHom e0 ≫ ·) p).trans (bl e0 q)).symm
private lemma fE {a : Type u} {x y : aP a} (f g : x ⟶ y) : f = g := by
 rcases f with ⟨_⟩; rcases g with ⟨_⟩; rfl
private def fG : discreteCatFunctor.{u} ⊣ Cat.objects.{u, u} := aK
  { homEquiv := fun _ _ =>
     { toFun := fun F => am fun s => tO F ⟨s⟩, invFun := fun f => (tC (aN fun s => f s))
       left_inv := fun F => bN (ad (fun ⟨_⟩ => rfl) (fun ⟨s1⟩ ⟨s2⟩ m => by
         have a : s1 = s2 := m.eq; subst a; have b : m = 𝟙 (Discrete.mk s1) := fE _ _; subst b
         exact ((au _).symm.trans (bq (· ≫ _) (zI (tF F) ⟨s1⟩).symm)).trans (au _).symm))
       right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun f g =>
     bN (ad (fun ⟨_⟩ => rfl) (fun ⟨s1⟩ ⟨s2⟩ m => by
       have a : s1 = s2 := m.eq; subst a; have b : m = 𝟙 (Discrete.mk s1) := fE _ _; subst b
       change 𝟙 (g (f s1)) = 𝟙 _ ≫ 𝟙 (g (f s1)) ≫ 𝟙 _
       rw [au, au]))
    homEquiv_naturality_right := fun _ _ => rfl }

/-! ## Section 5. Directness, finiteness, cocontinuity refutation, and sharp independence -/

/-- A function `deg : K → Fin n` is a finite-height direct grading on a small category `K`. -/
def IsDirectGrading {K : Type u} [SmallCategory K] {n : ℕ} (deg : K → Fin n) : Prop :=
  ∀ ⦃x y : K⦄ (f : x ⟶ y), deg x ≤ deg y ∧ (deg x = deg y → ∃ h : x = y, f = eqToHom h)

/-- A small category `K` is a direct category of height `n`. -/
def IsDirectOfHeight (n : ℕ) (K : Type u) [SmallCategory K] : Prop :=
  ∃ deg : K → Fin n, IsDirectGrading deg

/-- A small category `K` is strictly discrete (skeletal discrete). -/
def IsStrictDiscrete (K : Type u) [SmallCategory K] : Prop :=
  ∀ ⦃x y : K⦄ (f : x ⟶ y), ∃ h : x = y, f = eqToHom h

/-- A small category `K` is finite if its object type and all of its hom-types are finite. -/
def IsFiniteSmallCategory (K : Type u) [SmallCategory K] : Prop :=
  Finite K ∧ ∀ x y : K, Finite (x ⟶ y)

/-- The codiscrete (chaotic / indiscrete) category wrapper on a type `X`. -/
structure Codiscrete (X : Type u) : Type u where
  val : X

/-- Small-category structure on `Codiscrete X` with `Hom x y = PUnit`. -/
instance instSmallCategoryCodiscrete (X : Type u) : SmallCategory (Codiscrete X) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The codiscrete-category diagram `Type u ⥤ Cat.{u, u}` sending `X` to `Cat.of (Codiscrete
X)`. -/
def codiscreteCatFunctor : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (Codiscrete X)
  map f := ({ obj := fun x ↦ ⟨f x.val⟩, map := fun _ ↦ PUnit.unit } :
    Codiscrete _ ⥤ Codiscrete _).toCatHom

private abbrev cF := @IsDirectOfHeight
private abbrev cG := @IsStrictDiscrete
private abbrev cH := @IsFiniteSmallCategory
private abbrev cI := @Codiscrete
private lemma fH {J : Type u} [ar J] {F : J ⥤ Cat.{u, u}}
 {s : Cocone F} (d : IsColimit s) (x : s.pt) :
 ∃ (j : J) (y : F.obj j), tO (s.ι.app j) y = x := by
 by_contra hnone
 let a : ∀ z : s.pt, Decidable (∃ (j : J) (y : F.obj j), tO (s.ι.app j) y = z) :=
  fun _ => Classical.propDecidable _
 let B : Cat.{u, u} := bO (cI (ULift.{u} Bool))
 let t : Cocone F :=
  { pt := B
    ι :=
     { app := fun j => ({ obj := fun _ => ⟨ULift.up true⟩, map := fun _ => ⟨⟩ } :
        F.obj j ⥤ cI (ULift.{u} Bool)).toCatHom
       naturality := fun {_ _} _ => bN (ad (fun _ => rfl) (fun _ _ _ => rfl)) } }
 let h : s.pt ⟶ B := ({ obj := fun _ => ⟨ULift.up true⟩, map := fun _ => ⟨⟩ } :
  s.pt ⥤ cI (ULift.{u} Bool)).toCatHom
 let e : s.pt ⟶ B := (
   { obj := fun z => ⟨ULift.up (@dite _ _ (a z) (fun _ => true) (fun _ => false))⟩
     map := fun _ => ⟨⟩ } : s.pt ⥤ cI (ULift.{u} Bool)).toCatHom
 have c : h = e := (d.uniq t h fun _ => rfl).trans (d.uniq t e fun j =>
  bN (ad (fun y => by
    let _ := a; change (⟨ULift.up (dite _ _ _)⟩ : cI (ULift.{u} Bool)) = ⟨ULift.up true⟩
    rw [dif_pos ⟨j, y, rfl⟩])
   (fun _ _ _ => rfl))).symm
 have b := bq (fun g : s.pt ⟶ B => (tO g x).val.down) c
 let _ := a; change true = dite _ (fun _ => true) (fun _ => false) at b; rw [dif_neg hnone] at b
 exact Bool.noConfusion b
private lemma fI {J : Type u} [ar J] [IsFiltered J] {d : Type u} [bJ d] (b : d → J) :
 ∃ (c : J), ∀ a : d, bD (b a ⟶ c) := by
 induction d using Finite.induction_empty_option with
 | of_equiv e ih =>
  obtain ⟨c, h⟩ := ih (fun x => b (e x))
  exact ⟨c, fun a => by simpa [e.apply_symm_apply] using h (e.symm a)⟩
 | h_empty => exact ⟨IsFiltered.nonempty.some, fun a => bA a⟩
 | h_option ih =>
  obtain ⟨j₁, g⟩ := ih (fun x => b (some x))
  let c := bf j₁ (b none); refine ⟨c, fun a => ?_⟩
  cases a with
  | none => exact ⟨bb j₁ (b none)⟩
  | some x => exact ⟨(g x).some ≫ ba j₁ (b none)⟩
private lemma fJ {J : Type u} [ar J] [IsFiltered J]
 {b : Type u} [bJ b] {j₁ d : J} (u : b → (j₁ ⟶ d)) (v : b → (j₁ ⟶ d)) :
 ∃ (c : J) (w : d ⟶ c), ∀ a : b, u a ≫ w = v a ≫ w := by
 induction b using Finite.induction_empty_option with
 | of_equiv e ih =>
  obtain ⟨c, w, hw⟩ := ih (fun x => u (e x)) (fun x => v (e x))
  exact ⟨c, w, fun a => by simpa [e.apply_symm_apply] using hw (e.symm a)⟩
 | h_empty => exact ⟨d, 𝟙 d, fun a => bA a⟩
 | h_option ih =>
  obtain ⟨c, w, hw⟩ := ih (fun x => u (some x)) (fun x => v (some x))
  let g := bg (u none ≫ w) (v none ≫ w); let w' : c ⟶ g := bc (u none ≫ w) (v none ≫ w)
  refine ⟨g, w ≫ w', fun a => ?_⟩
  cases a with
  | none => rw [← aw, ← aw]; exact bd (u none ≫ w) (v none ≫ w)
  | some x => rw [← aw, ← aw, hw x]
private def fK {C : Type u} [ar C] (d : cG C) (P Q : Cᵒᵖ ⥤ Type u) :
 (P ⟶ Q) ≃ (∀ c : C, P.obj (op c) → Q.obj (op c)) where
 toFun α c x := α.app (op c) x
 invFun f :=
  { app := fun c => am (f c.unop)
    naturality := fun {c₁ c₂} m => cN.{u} (fun x => by
     obtain ⟨h, a⟩ := d m.unop; have b : c₁ = c₂ := bq op h.symm; subst b
     have hm' : m = 𝟙 c₁ := aL (a.trans (bm c₁.unop _))
     rw [hm', P.map_id, Q.map_id]; rfl) }
 left_inv α := aj (funext fun c => cN.{u} (fun _ => rfl))
 right_inv _ := rfl
private lemma fM {C : Type u} [ar C] (H : cG C) [bJ C] (P : Cᵒᵖ ⥤ Type u)
 (hP : ∀ c : C, bJ (P.obj (op c)))
 {J : Type u} [ar J] [IsFiltered J] {M : J ⥤ (Cᵒᵖ ⥤ Type u)}
 {s : Cocone M} (hs : IsColimit s) :
 (∀ f : P ⟶ s.pt, ∃ (j : J) (g : P ⟶ M.obj j), g ≫ s.ι.app j = f) ∧
 (∀ {j₁ l : J} (e : P ⟶ M.obj j₁) (d : P ⟶ M.obj l), e ≫ s.ι.app j₁ = d ≫ s.ι.app l →
  ∃ (U : J) (Y : j₁ ⟶ U) (X : l ⟶ U), e ≫ M.map Y = d ≫ M.map X) := by
 have _ : ∀ c : C, bJ (P.obj (op c)) := hP; let S : Type u := (c : C) × P.obj (op c)
 let _ : Fintype C := Fintype.ofFinite C
 let _ : ∀ c : C, Fintype (P.obj (op c)) := fun c => Fintype.ofFinite (P.obj (op c))
 have _ : bJ S := bI S
 have E : ∀ c : C, IsColimit (((bM Cᵒᵖ (Type u)).obj (op c)).mapCocone s) :=
  fun c => isColimitOfPreserves ((bM Cᵒᵖ (Type u)).obj (op c)) hs
 refine ⟨fun f => ?_, fun {j₁ l} e d h12 => ?_⟩
 · have m : ∀ p : S, ∃ (j : J) (y : (M.obj j).obj (op p.1)),
    (s.ι.app j).app (op p.1) y = f.app (op p.1) p.2 := fun p =>
    Types.jointly_surjective (M ⋙ (bM Cᵒᵖ (Type u)).obj (op p.1)) (E p.1) (f.app (op p.1) p.2)
   choose B y Z using m; obtain ⟨A, n⟩ := fI B
   let g : P ⟶ M.obj A := (fK H P (M.obj A)).symm
    fun c x => (M.map (n ⟨c, x⟩).some).app (op c) (y ⟨c, x⟩)
   refine ⟨A, g, (fK H P s.pt).injective (funext fun c => funext fun x => ?_)⟩
   have hw : (s.ι.app A).app (op c) ((M.map (n ⟨c, x⟩).some).app (op c) (y ⟨c, x⟩)) =
    (s.ι.app (B ⟨c, x⟩)).app (op c) (y ⟨c, x⟩) :=
    ac (ak (s.w (n ⟨c, x⟩).some) (op c)) (y ⟨c, x⟩)
   exact (show (g ≫ s.ι.app A).app (op c) x = _ from hw).trans (Z ⟨c, x⟩)
 · let i := bf j₁ l; let u₁ : j₁ ⟶ i := ba j₁ l; let u₂ : l ⟶ i := bb j₁ l
   have m : ∀ p : S, ∃ (k : J) (v : i ⟶ k),
    (M.map v).app (op p.1) ((e ≫ M.map u₁).app (op p.1) p.2) =
     (M.map v).app (op p.1) ((d ≫ M.map u₂).app (op p.1) p.2) := fun p => by
    have Q : (s.ι.app i).app (op p.1) ((e ≫ M.map u₁).app (op p.1) p.2) =
     (s.ι.app i).app (op p.1) ((d ≫ M.map u₂).app (op p.1) p.2) := by
     have hw₁ := ac (ak (s.w u₁) (op p.1)) (e.app (op p.1) p.2)
     have hw₂ := ac (ak (s.w u₂) (op p.1)) (d.app (op p.1) p.2)
     exact hw₁.trans ((ac (ak h12 (op p.1)) p.2).trans hw₂.symm)
    obtain ⟨k, v₁, v₂, N⟩ := (Types.FilteredColimit.isColimit_eq_iff
     (M ⋙ (bM Cᵒᵖ (Type u)).obj (op p.1)) (E p.1)).1 Q
    let k' := bg v₁ v₂; let q : k ⟶ k' := bc v₁ v₂; refine ⟨k', v₁ ≫ q, ?_⟩
    have hq : v₁ ≫ q = v₂ ≫ q := bd v₁ v₂
    have h1 : (M.map (v₁ ≫ q)).app (op p.1) ((e ≫ M.map u₁).app (op p.1) p.2) =
     (M.map q).app (op p.1) ((M.map v₁).app (op p.1) ((e ≫ M.map u₁).app (op p.1) p.2)) := by
     rw [M.map_comp]; rfl
    have V : (M.map (v₂ ≫ q)).app (op p.1) ((d ≫ M.map u₂).app (op p.1) p.2) =
     (M.map q).app (op p.1) ((M.map v₂).app (op p.1) ((d ≫ M.map u₂).app (op p.1) p.2)) := by
     rw [M.map_comp]; rfl
    rw [← hq] at V; exact h1.trans ((bq ((M.map q).app (op p.1)) N).trans V.symm)
   choose r v N using m; obtain ⟨t, D⟩ := fI r
   let a : S → (i ⟶ t) := fun p => v p ≫ (D p).some
   let L : J := t
   have G : ∃ (o : J) (w : t ⟶ o), ∀ p : S,
    (M.map (a p ≫ w)).app (op p.1) ((e ≫ M.map u₁).app (op p.1) p.2) =
     (M.map (a p ≫ w)).app (op p.1) ((d ≫ M.map u₂).app (op p.1) p.2) ∧
     (∀ K : S, a p ≫ w = a K ≫ w) := by
    by_cases hne : bD S
    · let b := hne.some; obtain ⟨o, w, hw⟩ := fJ a (fun _ => a b)
      refine ⟨o, w, fun p => ⟨?_, fun K => (hw p).trans (hw K).symm⟩⟩
      have h : ∀ z, (M.map (a p ≫ w)).app (op p.1) z =
       (M.map ((D p).some ≫ w)).app (op p.1) ((M.map (v p)).app (op p.1) z) := fun z => by
       dsimp [a]; rw [aw, M.map_comp]; rfl
      rw [h, h, N p]
    · exact ⟨t, 𝟙 t, fun p => bC (hne ⟨p⟩)⟩
   by_cases hne : bD S
   · obtain ⟨o, w, hw⟩ := G; let b := hne.some
     refine ⟨o, u₁ ≫ a b ≫ w, u₂ ≫ a b ≫ w, (fK H P (M.obj o)).injective
       (funext fun c => funext fun x => ?_)⟩
     have W := (hw ⟨c, x⟩).1; have F : a ⟨c, x⟩ ≫ w = a b ≫ w := (hw ⟨c, x⟩).2 b; rw [F] at W
     have T : (e ≫ M.map (u₁ ≫ a b ≫ w)).app (op c) x =
      (M.map (a b ≫ w)).app (op c) ((e ≫ M.map u₁).app (op c) x) := by
      rw [M.map_comp]; rfl
     have R : (d ≫ M.map (u₂ ≫ a b ≫ w)).app (op c) x =
      (M.map (a b ≫ w)).app (op c) ((d ≫ M.map u₂).app (op c) x) := by
      rw [M.map_comp]; rfl
     exact (show (e ≫ M.map (u₁ ≫ a b ≫ w)).app (op c) x =
      (d ≫ M.map (u₂ ≫ a b ≫ w)).app (op c) x from T.trans (W.trans R.symm))
   · exact ⟨i, u₁, u₂, (fK H P (M.obj i)).injective
      (funext fun c => funext fun x => bC (hne ⟨⟨c, x⟩⟩))⟩
private lemma fN {C : Type u} [ar C] {I : Type u} [ar I] (π : I ⥤ (Cᵒᵖ ⥤ Type u))
 (hC : cG C) (h5 : bJ C)
 (k2 : ∀ (i : I) (c : C), bJ ((π.obj i).obj (op c))) :
 PreservesFilteredColimitsOfSize.{u, u} (cg π) :=
 ⟨fun J _ _ => ⟨fun {M} => ⟨fun {s} hs => ⟨by
  have _ : bJ C := h5; have A := fun i : I => fM hC (π.obj i) (k2 i) hs
  have b2 : ∀ (t : Cocone (M ⋙ cg π)) {i : I} {j₁ j2 : J}
   (D : π.obj i ⟶ M.obj j₁) (B : π.obj i ⟶ M.obj j2),
   D ≫ s.ι.app j₁ = B ≫ s.ι.app j2 →
   tO (t.ι.app j₁) (a5 D) =
    tO (t.ι.app j2) (a5 B) :=
   fun t {i _ _} D B h12 => by
    obtain ⟨j3, w1, w2, hw⟩ := (A i).2 D B h12
    have k6 := bq (fun G : _ ⟶ t.pt => G.toFunctor.obj (a5 D)) (t.w w1).symm
    have k5 := bq (fun G : _ ⟶ t.pt => G.toFunctor.obj (a5 B)) (t.w w2).symm
    exact k6.trans ((bq (fun g => tO (t.ι.app j3) (a5 g)) hw).trans k5.symm)
  have o : ∀ {a₁ a₂ : a4 π s.pt} (m : a₁ ⟶ a₂),
   ∃ (j : J) (D : π.obj a₁.1 ⟶ M.obj j) (B : π.obj a₂.1 ⟶ M.obj j),
    D ≫ s.ι.app j = a₁.hom ∧ B ≫ s.ι.app j = a₂.hom ∧ π.map m.1 ≫ B = D := fun {a₁ a₂} m => by
   obtain ⟨j₁, D, j4⟩ := (A a₁.1).1 a₁.hom; obtain ⟨j2, B, j1⟩ := (A a₂.1).1 a₂.hom
   obtain ⟨j3, w1, w2, hw⟩ := (A a₁.1).2 D (π.map m.1 ≫ B) (by rw [j4, aw, j1, aa m])
   exact ⟨j3, D ≫ M.map w1, B ≫ M.map w2,
    by rw [aw, s.w w1, j4],
    by rw [aw, s.w w2, j1],
    by rw [← aw, ← hw]⟩
  let E (t : Cocone (M ⋙ cg π)) (a : a4 π s.pt) : t.pt :=
   (t.ι.app ((A a.1).1 a.hom).choose).toFunctor.obj (a5 ((A a.1).1 a.hom).choose_spec.choose)
  have n : ∀ (t : Cocone (M ⋙ cg π)) (a : a4 π s.pt) {j : J} (g : π.obj a.1 ⟶ M.obj j),
   g ≫ s.ι.app j = a.hom →
   E t a = tO (t.ι.app j) (a5 g) :=
   fun t a {_} g hg => b2 t _ g (((A a.1).1 a.hom).choose_spec.choose_spec.trans (Eq.symm hg))
  have r : ∀ (t : Cocone (M ⋙ cg π)) {a₁ a₂ : a4 π s.pt} (m : a₁ ⟶ a₂)
   {j j' : J} (D : π.obj a₁.1 ⟶ M.obj j) (B : π.obj a₂.1 ⟶ M.obj j)
   (Q : π.obj a₁.1 ⟶ M.obj j') (F : π.obj a₂.1 ⟶ M.obj j')
   (h1 : D ≫ s.ι.app j = a₁.hom) (U : B ≫ s.ι.app j = a₂.hom)
   (hw : π.map m.1 ≫ B = D)
   (d1 : Q ≫ s.ι.app j' = a₁.hom) (P : F ≫ s.ι.app j' = a₂.hom)
   (c3 : π.map m.1 ≫ F = Q),
   eqToHom (n t a₁ D h1) ≫ (tF (t.ι.app j)).map (a6 m.1 hw : a5 D ⟶ a5 B) ≫
    eqToHom (n t a₂ B U).symm =
   eqToHom (n t a₁ Q d1) ≫ (tF (t.ι.app j')).map (a6 m.1 c3 : a5 Q ⟶ a5 F) ≫
    eqToHom (n t a₂ F P).symm :=
   fun t {a₁ a₂} m {_ _} D B Q F h1 U hw d1 P c3 => by
    obtain ⟨k, u, u', hu₂⟩ := (A a₂.1).2 B F (U.trans P.symm)
    have hu₁ : D ≫ M.map u = Q ≫ M.map u' := by rw [← hw, ← c3, aw, aw, hu₂]
    have Z : ∀ {T : J} (p₁ : π.obj a₁.1 ⟶ M.obj T)
     (p₂ : π.obj a₂.1 ⟶ M.obj T) (N : p₁ ≫ s.ι.app T = a₁.hom)
     (L : p₂ ≫ s.ι.app T = a₂.hom) (b1 : π.map m.1 ≫ p₂ = p₁) (H : T ⟶ k),
     eqToHom (n t a₁ p₁ N) ≫ (tF (t.ι.app T)).map (a6 m.1 b1 : a5 p₁ ⟶ a5 p₂) ≫
      eqToHom (n t a₂ p₂ L).symm =
     eqToHom (n t a₁ (p₁ ≫ M.map H) (by rw [aw, s.w H, N])) ≫ (tF (t.ι.app k)).map (a6 m.1
       (by dsimp; rw [← aw, b1]) :
       a5 (p₁ ≫ M.map H) ⟶ a5 (p₂ ≫ M.map H)) ≫
      eqToHom (n t a₂ (p₂ ≫ M.map H) (by rw [aw, s.w H, L])).symm :=
     fun {T} p₁ p₂ N L b1 H => by
      let pm : a5 p₁ ⟶ a5 p₂ := a6 m.1 b1; have hc := dr (t.w H).symm pm
      have j5 := bq (fun G : (cg π).obj (M.obj T) ⟶ t.pt =>
       G.toFunctor.obj (a5 p₁)) (t.w H).symm
      have h4 := bq (fun G : (cg π).obj (M.obj T) ⟶ t.pt =>
       G.toFunctor.obj (a5 p₂)) (t.w H)
      have j0 : (a8 (M.map H)).map pm = (a6 m.1 (by dsimp; rw [← aw, b1]) :
        a5 (p₁ ≫ M.map H) ⟶ a5 (p₂ ≫ M.map H)) :=
       a9 _ _ rfl
      have hc' : (tF (t.ι.app T)).map pm = eqToHom j5 ≫ (tF (t.ι.app k)).map
        ((a8 (M.map H)).map pm) ≫ eqToHom h4 := by
       have h0 := bq (· ≫ eqToHom h4) hc; simp only [aw, bl, bm, av] at h0; exact h0
      have he2' : tO (t.ι.app k) (a5 (p₂ ≫ M.map H)) =
       tO (t.ι.app T) (a5 p₂) := h4
      have he1' : tO (t.ι.app T) (a5 p₁) =
       tO (t.ι.app k) (a5 (p₁ ≫ M.map H)) := j5
      change (tF (t.ι.app T)).map pm = eqToHom he1' ≫ _ ≫ eqToHom he2' at hc'
      have d0 : ∀ {z1 z2 z3 z4 z5 z6 : t.pt} (a : z1 ⟶ z2) (b : z2 ⟶ z3)
       (c : z3 ⟶ z4) (d : z4 ⟶ z5) (e : z5 ⟶ z6),
       a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ (d ≫ e) := by
       intros; simp only [aw]
      exact (bq (fun z => eqToHom (n t a₁ p₁ N) ≫ z ≫ eqToHom (n t a₂ p₂ L).symm)
       (hc'.trans (bq (fun u => eqToHom he1' ≫ (tF (t.ι.app k)).map u ≫ eqToHom he2') j0))).trans
       ((d0 _ _ _ _ _).trans (bs (fun p q => p ≫ _ ≫ q) (bl _ _) (bl _ _)))
    refine (Z D B h1 U hw u).trans (Eq.trans ?_ (Z Q F d1 P c3 u').symm)
    have c0 : ∀ (q1 Y : π.obj a₁.1 ⟶ M.obj k) (_ : q1 = Y)
     (q2 X : π.obj a₂.1 ⟶ M.obj k) (_ : q2 = X)
     (r1 : q1 ≫ s.ι.app k = a₁.hom) (r2 : q2 ≫ s.ι.app k = a₂.hom)
     (j7 : π.map m.1 ≫ q2 = q1)
     (j9 : Y ≫ s.ι.app k = a₁.hom) (j8 : X ≫ s.ι.app k = a₂.hom)
     (h7 : π.map m.1 ≫ X = Y),
     eqToHom (n t a₁ q1 r1) ≫ (tF (t.ι.app k)).map (a6 m.1 j7 : a5 q1 ⟶ a5 q2) ≫
      eqToHom (n t a₂ q2 r2).symm =
     eqToHom (n t a₁ Y j9) ≫ (tF (t.ι.app k)).map (a6 m.1 h7 : a5 Y ⟶ a5 X) ≫
      eqToHom (n t a₂ X j8).symm := by
     rintro _ _ rfl _ _ rfl _ _ _ _ _ _; rfl
    exact c0 _ _ hu₁ _ _ hu₂ (by rw [aw, s.w u, h1])
     (by rw [aw, s.w u, U]) _ (by rw [aw, s.w u', d1])
     (by rw [aw, s.w u', P]) _
  let h6 (t : Cocone (M ⋙ cg π)) : a4 π s.pt ⥤ t.pt :=
   { obj := E t
     map := fun {a₁ a₂} m =>
      let l := o m; let D := l.choose_spec.choose; let B := l.choose_spec.choose_spec.choose
      let S := l.choose_spec.choose_spec.choose_spec
      eqToHom (n t a₁ D S.1) ≫ (tF (t.ι.app l.choose)).map (a6 m.1 S.2.2 : a5 D ⟶ a5 B) ≫
       eqToHom (n t a₂ B S.2.1).symm
     map_id := fun a => by
      obtain ⟨j, g, hg⟩ := (A a.1).1 a.hom
      have f0 : π.map (𝟙 a.1) ≫ g = g := by rw [π.map_id, au]
      let S := (o (𝟙 a)).choose_spec.choose_spec.choose_spec
      refine (r t (𝟙 a) _ _ g g S.1 S.2.1 S.2.2 hg hg f0).trans ?_; let k1 : a ⟶ a := 𝟙 a
      have k8 : (a6 k1.1 f0 : a5 g ⟶ a5 g) = 𝟙 _ := a9 _ _ rfl
      let Tj : a4 π (M.obj j) ⥤ t.pt := (tF (t.ι.app j))
      have j6 : ∀ {x y : t.pt} (h : x = y), eqToHom h ≫ 𝟙 y ≫ eqToHom h.symm = 𝟙 x := by
       rintro _ _ rfl; simp only [bm, au]
      exact (bq (fun u => eqToHom _ ≫ Tj.map u ≫ eqToHom _) k8).trans
       (by rw [Tj.map_id]; exact j6 _)
     map_comp := fun {a₁ a₂ a3} m₁ m₂ => by
      obtain ⟨j₁, D, B, h1, U, k4⟩ := o m₁; obtain ⟨j2, F, g3, P, h3, k3⟩ := o m₂
      obtain ⟨k, u₁, u₂, hu⟩ := (A a₂.1).2 B F (U.trans P.symm)
      let p₁ := D ≫ M.map u₁; let p₂ := B ≫ M.map u₁; let p3 := g3 ≫ M.map u₂
      have N : p₁ ≫ s.ι.app k = a₁.hom := by dsimp [p₁]; rw [aw, s.w u₁, h1]
      have L : p₂ ≫ s.ι.app k = a₂.hom := by dsimp [p₂]; rw [aw, s.w u₁, U]
      have h8 : p3 ≫ s.ι.app k = a3.hom := by dsimp [p3]; rw [aw, s.w u₂, h3]
      have a2 : π.map m₁.1 ≫ p₂ = p₁ := by dsimp [p₁, p₂]; rw [← aw, k4]
      have a0 : π.map m₂.1 ≫ p3 = p₂ := by dsimp [p₂, p3]; rw [← aw, k3, hu]
      have a1 : π.map (m₁.1 ≫ m₂.1) ≫ p3 = p₁ := by rw [π.map_comp, aw, a0, a2]
      let W := (o (m₁ ≫ m₂)).choose_spec.choose_spec.choose_spec
      let f2 := (o m₁).choose_spec.choose_spec.choose_spec
      let f1 := (o m₂).choose_spec.choose_spec.choose_spec
      refine (r t (m₁ ≫ m₂) _ _ p₁ p3 W.1 W.2.1 W.2.2 N h8 a1).trans ?_
      have g0 := r t m₁ _ _ p₁ p₂ f2.1 f2.2.1 f2.2.2 N L a2
      have k7 := r t m₂ _ _ p₂ p3 f1.1 f1.2.1 f1.2.2 L h8 a0
      refine Eq.trans ?_ (bs (· ≫ ·) g0.symm k7.symm); let k0 : a₁ ⟶ a3 := m₁ ≫ m₂
      have k9 : (a6 k0.1 a1 : a5 p₁ ⟶ a5 p3) = (a6 m₁.1 a2 : a5 p₁ ⟶ a5 p₂) ≫ (a6 m₂.1 a0 :
        a5 p₂ ⟶ a5 p3) :=
       a9 _ _ rfl
      let Tk : a4 π (M.obj k) ⥤ t.pt := (tF (t.ι.app k))
      have hmid : ∀ {x y z : t.pt} (h : x = y) (v : y ⟶ z), eqToHom h.symm ≫ eqToHom h ≫ v = v := by
       rintro _ _ _ rfl v; rw [bm, au, au]
      refine (bq (fun u => eqToHom _ ≫ Tk.map u ≫ eqToHom _) k9).trans ?_
      rw [Tk.map_comp]; simp only [aw]; rw [hmid] }
  exact
   { desc := fun t => (tC (h6 t))
     fac := fun t j => bN (ad (fun a => by
       rcases a with ⟨ia, ⟨⟨⟩⟩, ha⟩
       exact n t (a5 (ha ≫ s.ι.app j)) ha rfl)
      (fun a₁ a₂ m => by
       rcases a₁ with ⟨i₁, ⟨⟨⟩⟩, e0⟩; rcases a₂ with ⟨i₂, ⟨⟨⟩⟩, d2⟩
       let S := (o ((a8 (s.ι.app j)).map m)).choose_spec; let sp' := S.choose_spec.choose_spec
       refine (r t ((a8 (s.ι.app j)).map m) _ _ e0 d2 sp'.1 sp'.2.1 sp'.2.2 rfl rfl (aa m)).trans ?_
       have h9 : (a6 ((a8 (s.ι.app j)).map m).1 (aa m) : a5 e0 ⟶ a5 d2) = m := a9 _ _ rfl
       exact bq (fun u => eqToHom _ ≫ (tF (t.ι.app j)).map u ≫ eqToHom _) h9))
     uniq := fun t V K => bN (ad (fun a => by
       obtain ⟨j, g, hg⟩ := (A a.1).1 a.hom
       have ha : a = (a8 (s.ι.app j)).obj (a5 g) := by
        rcases a with ⟨ia, ⟨⟨⟩⟩, _⟩; exact bq (fun f : π.obj ia ⟶ s.pt => a5 f) hg.symm
       exact (bq V.toFunctor.obj ha).trans ((bq (fun G : (cg π).obj (M.obj j) ⟶ t.pt =>
         G.toFunctor.obj (a5 g))
         (K j)).trans (n t a g hg).symm))
      (fun a₁ a₂ m => by
       obtain ⟨j, D, B, h1, U, hw⟩ := o m
       have c2 : a₁ = (a8 (s.ι.app j)).obj (a5 D) := by
        rcases a₁ with ⟨i₁, ⟨⟨⟩⟩, _⟩; exact bq (fun f : π.obj i₁ ⟶ s.pt => a5 f) h1.symm
       have c1 : a₂ = (a8 (s.ι.app j)).obj (a5 B) := by
        rcases a₂ with ⟨i₂, ⟨⟨⟩⟩, _⟩; exact bq (fun f : π.obj i₂ ⟶ s.pt => a5 f) U.symm
       let gm : a5 D ⟶ a5 B := a6 m.1 hw
       have hm : m = eqToHom c2 ≫ (a8 (s.ι.app j)).map gm ≫
        eqToHom c1.symm := by
        have c0 : ∀ (x y : a4 π s.pt) (ex : x = (a8 (s.ι.app j)).obj (a5 D))
         (ey : y = (a8 (s.ι.app j)).obj (a5 B))
         (u : x ⟶ y),
         eqToHom (bq aF ex.symm) ≫ u.1 ≫ eqToHom (bq aF ey) = gm.1 →
         u = eqToHom ex ≫ (a8 (s.ι.app j)).map gm ≫
          eqToHom ey.symm := by
         rintro _ _ rfl rfl u hu; rw [bm, bm, au, av] at hu ⊢; exact a9 _ _ hu
        exact c0 a₁ a₂ c2 c1 m (by simp only [bm, au, av]; rfl)
       have hc := dr (K j) gm
       have hu₁ : V.toFunctor.obj a₁ = E t a₁ := (bq V.toFunctor.obj c2).trans
         ((bq (fun G : (cg π).obj (M.obj j) ⟶ t.pt =>
          G.toFunctor.obj (a5 D))
          (K j)).trans (n t a₁ D h1).symm)
       have hu₂ : V.toFunctor.obj a₂ = E t a₂ := (bq V.toFunctor.obj c1).trans
         ((bq (fun G : (cg π).obj (M.obj j) ⟶ t.pt =>
          G.toFunctor.obj (a5 B))
          (K j)).trans (n t a₂ B U).symm)
       let S := (o m).choose_spec.choose_spec.choose_spec
       refine Eq.trans ?_ (bq (fun z => eqToHom hu₁ ≫ z ≫ eqToHom hu₂.symm)
        (r t m _ _ D B S.1 S.2.1 S.2.2 h1 U hw).symm)
       have hc' : V.toFunctor.map ((a8 (s.ι.app j)).map gm) =
        eqToHom (bq (fun G : (cg π).obj (M.obj j) ⟶ t.pt =>
         G.toFunctor.obj (a5 D)) (K j)) ≫
         (tF (t.ι.app j)).map gm ≫
        eqToHom (bq (fun G : (cg π).obj (M.obj j) ⟶ t.pt =>
         G.toFunctor.obj (a5 B)) (K j).symm) :=
        fA (K j) gm
       have g0 := (bq V.toFunctor.map hm).trans ((V.toFunctor.map_comp (eqToHom c2) _).trans
         (bs (· ≫ ·) (bn V.toFunctor c2) ((V.toFunctor.map_comp _ (eqToHom c1.symm)).trans
           (bs (· ≫ ·) hc' (bn V.toFunctor c1.symm)))))
       have R : ∀ {z1 z2 z3 z4 z5 z6 : t.pt} (e1 : z1 = z2) (e2 : z2 = z3)
        (u : z3 ⟶ z4) (e3 : z4 = z5) (e4 : z5 = z6) (eL : z1 = z3) (eR : z4 = z6),
        eqToHom e1 ≫ (eqToHom e2 ≫ u ≫ eqToHom e3) ≫ eqToHom e4 =
        eqToHom eL ≫ u ≫ eqToHom eR := by
        rintro _ _ _ _ _ _ rfl rfl u rfl rfl _ _; simp only [bm, au, av]
       refine g0.trans ?_
       have h3 : ∀ {w1 w2 w3 w4 w5 w6 : t.pt} (e1 : w1 = w2) (e2 : w2 = w3)
        (u : w3 ⟶ w4) (e3 : w4 = w5) (e4 : w5 = w6),
        eqToHom e1 ≫ (eqToHom e2 ≫ u ≫ eqToHom e3) ≫ eqToHom e4 =
        eqToHom (e1.trans e2) ≫ u ≫ eqToHom (e3.trans e4) :=
        fun e1 e2 u e3 e4 => R e1 e2 u e3 e4 _ _
       exact (h3 _ _ _ _ _).trans (R _ _ _ _ _ _ _).symm)) }⟩⟩⟩⟩

/-- Directness, finiteness, and filtered-colimit characterization of the collage `Collage C π`. -/
theorem collage_direct_and_finite_iff {C : Type u} [SmallCategory C]
    {I : Type u} [SmallCategory I] (π : I ⥤ (Cᵒᵖ ⥤ Type u)) (n : ℕ) :
    ((∃ deg : Collage C π → Fin (n + 1),
        IsDirectGrading deg ∧
          (∀ c : C, (deg ⟨Sum.inl c⟩).val = 0) ∧
          (∀ i : I, 1 ≤ (deg ⟨Sum.inr i⟩).val)) ↔
      IsStrictDiscrete C ∧ IsDirectOfHeight n I) ∧
    ((∀ i : I, ∃ c : C, Nonempty ((π.obj i).obj (op c))) →
      ∀ deg : Collage C π → Fin (n + 1),
        IsDirectGrading deg → (∀ c : C, (deg ⟨Sum.inl c⟩).val = 0) →
        ∀ i : I, 1 ≤ (deg ⟨Sum.inr i⟩).val) ∧
    (∀ (m : ℕ) (K : Type u) [SmallCategory K],
      IsDirectOfHeight m K → IsIdempotentComplete K) ∧
    (IsFiniteSmallCategory (Collage C π) ↔
      IsFiniteSmallCategory C ∧ IsFiniteSmallCategory I ∧
        ∀ (i : I) (c : C), Finite ((π.obj i).obj (op c))) ∧
    (IsStrictDiscrete C → Finite C →
      ((∀ (i : I) (c : C), Finite ((π.obj i).obj (op c))) ↔
        PreservesFilteredColimitsOfSize.{u, u} (displayedFamilial π))) := by
 refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, fun hC P => ⟨?_, ?_⟩⟩
 · rintro ⟨deg, hdeg, h0, h1⟩; refine ⟨fun c₁ c₂ f => ?_, ?_⟩
   · have hf := (hdeg (Collage.Hom.inl f : (⟨Sum.inl c₁⟩ : cf C π) ⟶ ⟨Sum.inl c₂⟩)).2
      (Fin.ext ((h0 c₁).trans (h0 c₂).symm))
     obtain ⟨p, a1⟩ := hf; have hc' : c₁ = c₂ := Sum.inl.inj (bq Collage.val p); subst hc'
     have : p = rfl := bB _ _; rw [this] at a1; exact ⟨rfl, Collage.Hom.inl.inj a1⟩
   · have hn : ∀ i : I, (deg ⟨Sum.inr i⟩).val - 1 < n := fun i => by
      have c1 := (deg ⟨Sum.inr i⟩).isLt; have e0 := h1 i; omega
     refine ⟨fun i => ⟨(deg ⟨Sum.inr i⟩).val - 1, hn i⟩, fun i₁ i₂ m => ?_⟩
     obtain ⟨l, b⟩ := hdeg (Collage.Hom.inr m : (⟨Sum.inr i₁⟩ : cf C π) ⟶ ⟨Sum.inr i₂⟩)
     refine ⟨Nat.sub_le_sub_right l 1, fun W => ?_⟩
     have V : (deg ⟨Sum.inr i₁⟩).val = (deg ⟨Sum.inr i₂⟩).val := by
      have := bq Fin.val W; dsimp at this; have d1 := h1 i₁; have d0 := h1 i₂; omega
     obtain ⟨q, Y⟩ := b (Fin.ext V); have hi' : i₁ = i₂ := Sum.inr.inj (bq Collage.val q); subst hi'
     have : q = rfl := bB _ _; rw [this] at Y; exact ⟨rfl, Collage.Hom.inr.inj Y⟩
 · rintro ⟨hC, ⟨o, N⟩⟩
   let deg : cf C π → Fin (n + 1) := fun x =>
    match x.val with
    | Sum.inl _ => ⟨0, Nat.zero_lt_succ n⟩
    | Sum.inr i => ⟨(o i).val + 1, Nat.succ_lt_succ (o i).isLt⟩
   refine ⟨deg, fun {x y} f => ?_, fun _ => rfl, fun i => Nat.le_add_left 1 (o i).val⟩
   cases f with
   | inl f => refine ⟨le_refl _, fun _ => ?_⟩; obtain ⟨p, rfl⟩ := hC f; subst p; exact ⟨rfl, rfl⟩
   | het _ => exact ⟨Nat.zero_le _, fun h => absurd (bq Fin.val h) (Nat.zero_ne_add_one _)⟩
   | inr m =>
    obtain ⟨l, b⟩ := N m; refine ⟨Nat.succ_le_succ l, fun h => ?_⟩
    obtain ⟨q, rfl⟩ := b (Fin.ext (Nat.succ.inj (bq Fin.val h))); subst q; exact ⟨rfl, rfl⟩
 · intro b2 deg hdeg h0 i; obtain ⟨c, ⟨s⟩⟩ := b2 i
   obtain ⟨_, b⟩ := hdeg (Collage.Hom.het s : (⟨Sum.inl c⟩ : cf C π) ⟶ ⟨Sum.inr i⟩); by_contra c1
   have Q : (deg ⟨Sum.inr i⟩).val = 0 := by omega
   obtain ⟨p, _⟩ := b (Fin.ext ((h0 c).trans Q.symm)); cases p
 · intro m K _ ⟨deg, hdeg⟩; refine ⟨fun X e _ => ?_⟩; obtain ⟨_, rfl⟩ := (hdeg e).2 rfl
   exact ⟨X, 𝟙 X, 𝟙 X, au _, au _⟩
 · rintro ⟨e1, d2⟩
   have _ : bJ (C ⊕ I) :=
    Finite.of_equiv (cf C π) ⟨Collage.val, Collage.mk, fun _ => rfl, fun _ => rfl⟩
   refine ⟨⟨Finite.of_injective (Sum.inl : C → C ⊕ I) Sum.inl_injective, fun c₁ c₂ =>
    Finite.of_equiv ((⟨Sum.inl c₁⟩ : cf C π) ⟶ ⟨Sum.inl c₂⟩)
     { toFun := fun f => match f with | .inl g => g
       invFun := fun g => (Collage.Hom.inl g : (⟨Sum.inl c₁⟩ : cf C π) ⟶ ⟨Sum.inl c₂⟩)
       left_inv := fun f => by cases f; rfl
       right_inv := fun _ => rfl }⟩,
    ⟨Finite.of_injective (Sum.inr : I → C ⊕ I) Sum.inr_injective, fun i₁ i₂ =>
     Finite.of_equiv ((⟨Sum.inr i₁⟩ : cf C π) ⟶ ⟨Sum.inr i₂⟩)
      { toFun := fun f => match f with | .inr g => g
        invFun := fun g => (Collage.Hom.inr g : (⟨Sum.inr i₁⟩ : cf C π) ⟶ ⟨Sum.inr i₂⟩)
        left_inv := fun f => by cases f; rfl
        right_inv := fun _ => rfl }⟩,
    fun i c => Finite.of_equiv ((⟨Sum.inl c⟩ : cf C π) ⟶ ⟨Sum.inr i⟩)
     { toFun := fun f => match f with | .het s => s
       invFun := fun s => (Collage.Hom.het s : (⟨Sum.inl c⟩ : cf C π) ⟶ ⟨Sum.inr i⟩)
       left_inv := fun f => by cases f; rfl
       right_inv := fun _ => rfl }⟩
 · rintro ⟨⟨hC, c3⟩, ⟨hI, c2⟩, F⟩; obtain ⟨D, ⟨r⟩⟩ := Finite.exists_equiv_fin C
   obtain ⟨nI, ⟨S⟩⟩ := Finite.exists_equiv_fin I
   let fn : C ⊕ I → Fin (D + nI)
    | .inl c => ⟨(r c).1, by omega⟩
    | .inr i => ⟨D + (S i).1, by omega⟩
   have _ : bJ (C ⊕ I) := Finite.of_injective fn (fun x y h => by
     rcases x with A | U <;> rcases y with T | E
     · have G : (r A).1 = (r T).1 := bq (fun z : Fin (D + nI) => z.1) h
       exact bq Sum.inl (r.injective (Fin.ext G))
     · have G : (r A).1 = D + (S E).1 := bq Fin.val h; have := (r A).2; omega
     · have G : D + (S U).1 = (r T).1 := bq Fin.val h; have := (r T).2; omega
     · have G : D + (S U).1 = D + (S E).1 := bq Fin.val h
       exact bq Sum.inr (S.injective (Fin.ext (by omega))))
   refine ⟨Finite.of_equiv (C ⊕ I) ⟨Collage.mk, Collage.val, fun _ => rfl, fun _ => rfl⟩,
    fun x y => ?_⟩
   rcases x with ⟨A | U⟩ <;> rcases y with ⟨T | E⟩
   · have _ := c3 A T
     exact Finite.of_equiv (A ⟶ T) ⟨Collage.Hom.inl, fun f => match f with | .inl g => g,
       fun _ => rfl, fun f => by cases f; rfl⟩
   · have _ := F E A
     exact Finite.of_equiv ((π.obj E).obj (op A))
      ⟨Collage.Hom.het, fun f => match f with | .het s => s, fun _ => rfl, fun f => by cases f; rfl⟩
   · exact @bI _ ⟨∅, fun f => by cases f⟩
   · have _ := c2 U E
     exact Finite.of_equiv (U ⟶ E) ⟨Collage.Hom.inr, fun f => match f with | .inr g => g,
       fun _ => rfl, fun f => by cases f; rfl⟩
 · exact fun F => fN π hC P F
 · intro H i B; let _ : ∀ c : C, bK ((π.obj i).obj (op c)) := fun _ => bi _
   let _ : bK C := bi C; let J : Type u := ∀ c : C, Finset ((π.obj i).obj (op c))
   let _ : ar J :=
    { Hom := fun s t => ULift.{u} (PLift (∀ c : C, s c ⊆ t c)), id := fun _ => ⟨⟨fun _ _ R => R⟩⟩
      comp := fun f g => ⟨⟨fun c _ R => g.down.down c (f.down.down c R)⟩⟩ }
   have _ : IsFiltered J :=
    { nonempty := ⟨fun _ => ∅⟩
      cocone_objs := fun s t => ⟨fun c => s c ∪ t c,
       ⟨⟨fun _ => Finset.subset_union_left⟩⟩, ⟨⟨fun _ => Finset.subset_union_right⟩⟩, trivial⟩
      cocone_maps := fun {s t} _ _ => ⟨t, ⟨⟨fun _ _ R => R⟩⟩, rfl⟩ }
   have k : ∀ {c₁ c₂ : Cᵒᵖ} (m : c₁ ⟶ c₂) (s : J) (x : (π.obj i).obj c₁),
    x ∈ s c₁.unop → (π.obj i).map m x ∈ s c₂.unop := fun {c₁ c₂} m s x R => by
    obtain ⟨p, hm⟩ := hC m.unop; have hc' : c₁ = c₂ := bq op p.symm; subst hc'
    have hm' : m = 𝟙 c₁ := aL (hm.trans (bm c₁.unop _))
    have b : (π.obj i).map m x = x := by rw [hm', (π.obj i).map_id]; rfl
    rwa [b]
   let M : J ⥤ (Cᵒᵖ ⥤ Type u) :=
    { obj := fun s =>
       { obj := fun c => { x : (π.obj i).obj c // x ∈ s c.unop }
         map := fun m => am fun y => ⟨(π.obj i).map m y.1, k m s y.1 y.2⟩
         map_id := fun c => cN.{u} (fun y => bt (ac (zI (π.obj i) c) y.1))
         map_comp := fun {_ _ _} m₁ m₂ => cN.{u} (fun y => bt (c8 (π.obj i) m₁ m₂ y.1)) }
      map := fun h =>
       { app := fun c => am fun y => ⟨y.1, h.down.down c.unop y.2⟩
         naturality := fun {_ _} _ => rfl } }
   let b1 : Cocone M :=
    { pt := π.obj i
      ι :=
       { app := fun _ =>
          { app := fun _ => am Subtype.val, naturality := fun {_ _} _ => rfl }
         naturality := fun {_ _} _ =>
          aj (funext fun _ => cN.{u} (fun _ => rfl)) } }
   have a2 : IsColimit b1 := evaluationJointlyReflectsColimits _ fun c =>
     let d (x : (π.obj i).obj c) : J :=
      fun c' => if h : c' = c.unop then {cast (by rw [h]) x} else ∅
     have j (x : (π.obj i).obj c) : x ∈ d x c.unop := by
      dsimp [d]; rw [if_pos rfl]; exact Finset.mem_singleton_self x
     { desc := fun t => am fun x => t.ι.app (d x) ⟨x, j x⟩
       fac := fun t s => cN.{u} fun y =>
        have l : d y.1 ⟶ s := ⟨⟨fun c' z Q => by
         dsimp [d] at Q; split_ifs at Q with p
         · subst p; rcases Finset.mem_singleton.mp Q with rfl; exact y.2
         · exact bC (Finset.notMem_empty z Q)⟩⟩
        (ac (t.w l) ⟨y.1, j y.1⟩).symm
       uniq := fun _ _ hm => cN.{u} fun x =>
        ac (hm (d x)) ⟨x, j x⟩ }
   have _ : PreservesColimitsOfShape J (cg π) := H.preserves_filtered_colimits J
   let a3 := isColimitOfPreserves (cg π) a2; obtain ⟨s, a, ha⟩ := fH a3 (a5 (𝟙 (π.obj i)))
   have Z : a.hom ≫ b1.ι.app s = eqToHom (bq π.obj (bq aF ha)) ≫ 𝟙 (π.obj i) := by
    have a0 : ∀ (x y : a4 π (π.obj i)) (h : x = y),
     x.hom = eqToHom (bq π.obj (bq aF h)) ≫ y.hom := by
     rintro _ _ rfl; exact (au _).symm
    exact a0 _ _ ha
   have q : a.1 = i := bq aF ha
   let g : (π.obj i).obj (op B) → { x : (π.obj i).obj (op B) // x ∈ s B } :=
    fun x => a.hom.app (op B) ((eqToHom (bq π.obj q.symm)).app (op B) x)
   have L : Function.Injective g := fun x1 x2 hg => by
    have G : ∀ x, (g x).1 = x := fun x => by
     have := ac (ak Z (op B)) ((eqToHom (bq π.obj q.symm)).app (op B) x)
     change (g x).1 = (eqToHom (bq π.obj q.symm) ≫
      eqToHom (bq π.obj q) ≫ 𝟙 (π.obj i)).app (op B) x at this
     simpa [bl] using this
    exact (G x1).symm.trans ((bq Subtype.val hg).trans (G x2))
   exact Finite.of_injective g L

/-- Ahrens-North-Shulman-Tsementzis direct-category derivative recovery. -/
theorem direct_derivative_collage_equivalence {K : Type u} [SmallCategory K] {n : ℕ}
    (deg : K → Fin (n + 1)) (hdeg : IsDirectGrading deg) :
    ∃ (K₀ K₁ : Type u) (_ : SmallCategory K₀) (_ : SmallCategory K₁)
      (π : K₁ ⥤ (K₀ᵒᵖ ⥤ Type u)),
      IsStrictDiscrete K₀ ∧
      IsDirectOfHeight n K₁ ∧
      Nonempty (K ≌ Collage K₀ π) ∧
      Nonempty ((Kᵒᵖ ⥤ Type u) ≌ PresheafGrothendieck (displayedFamilial π)) := by
 let K₀ : Type u := { x : K // (deg x).val = 0 }; let K₁ : Type u := { y : K // 1 ≤ (deg y).val }
 let _ : ar K₀ := { Hom := fun e d => e.1 ⟶ d.1, id := fun x => 𝟙 x.1, comp := fun f g => f ≫ g }
 let _ : ar K₁ := { Hom := fun c b => c.1 ⟶ b.1, id := fun y => 𝟙 y.1, comp := fun f g => f ≫ g }
 let π : K₁ ⥤ (K₀ᵒᵖ ⥤ Type u) :=
  { obj := fun y =>
     { obj := fun x => x.unop.1 ⟶ y.1, map := fun m => am fun f => m.unop ≫ f
       map_id := fun _ => cN.{u} (fun f => au f)
       map_comp := fun {_ _ _} _ _ => cN.{u} (fun _ => aw _ _ _) }
    map := fun g =>
     { app := fun _ => am fun f => f ≫ g, naturality := fun {_ _} _ => cN.{u} (fun _ => aw _ _ _) }
    map_id := fun _ => aj (funext fun _ => cN.{u} (fun f => av f))
    map_comp := fun {_ _ _} _ _ =>
     aj (funext fun _ => cN.{u} (fun _ => (aw _ _ _).symm)) }
 have r : cG K₀ := fun e d f => by
  obtain ⟨h, rfl⟩ := (hdeg f).2 (Fin.ext (e.2.trans d.2.symm))
  rcases e with ⟨e, w⟩; rcases d with ⟨d, t⟩; dsimp at h; subst h; exact ⟨rfl, rfl⟩
 have q : cF n K₁ := ⟨fun y => ⟨(deg y.1).val - 1, by have := (deg y.1).isLt; have := y.2; omega⟩,
   fun c b f => by
    obtain ⟨i, p⟩ := hdeg f; refine ⟨Nat.sub_le_sub_right i 1, fun B => ?_⟩
    have A : (deg c.1).val = (deg b.1).val := by
     have := bq Fin.val B; dsimp at this; have := c.2; have := b.2; omega
    obtain ⟨h, rfl⟩ := p (Fin.ext A); rcases c with ⟨c, _⟩; rcases b with ⟨b, _⟩
    dsimp at h; subst h; exact ⟨rfl, rfl⟩⟩
 let a : cf K₀ π ⥤ K :=
  { obj := fun z => match z.val with | Sum.inl x => x.1 | Sum.inr y => y.1
    map := fun f =>
     match f with
     | .inl g => g
     | .het s => s
     | .inr g => g
    map_id := fun z => by rcases z with ⟨_ | _⟩ <;> rfl
    map_comp := fun f g => by cases f <;> cases g <;> rfl }
 have j : a.FullyFaithful :=
  { preimage := fun {z1 o} f =>
     match z1, o, f with
     | ⟨Sum.inl _⟩, ⟨Sum.inl _⟩, f => Collage.Hom.inl f
     | ⟨Sum.inl _⟩, ⟨Sum.inr _⟩, f => Collage.Hom.het f
     | ⟨Sum.inr _⟩, ⟨Sum.inr _⟩, f => Collage.Hom.inr f
     | ⟨Sum.inr y⟩, ⟨Sum.inl x⟩, f =>
      bC (by
       have i : (deg y.1).val ≤ (deg x.1).val := (hdeg f).1
       have := y.2; have := x.2; omega)
    map_preimage := fun {z1 o} f => by
     rcases z1 with ⟨_ | y⟩ <;> rcases o with ⟨x | _⟩
     · rfl
     · rfl
     · exact bC (by
       have h1 : (deg y.1).val ≤ (deg x.1).val := (hdeg f).1
       have h2 := y.2; have h3 := x.2; omega)
     · rfl
    preimage_map := fun f => by cases f <;> rfl }
 have _ : a.Full := j.full; have _ : a.Faithful := j.faithful
 have _ : a.EssSurj := ⟨fun x => by
  by_cases hz : (deg x).val = 0
  · exact ⟨⟨Sum.inl ⟨x, hz⟩⟩, ⟨bF x⟩⟩
  · exact ⟨⟨Sum.inr ⟨x, Nat.pos_of_ne_zero hz⟩⟩, ⟨bF x⟩⟩⟩
 have _ : a.IsEquivalence := {}; let k : K ≌ cf K₀ π := a.asEquivalence.symm
 obtain ⟨l, _⟩ := collage_presheaf_fibredEquivalence K₀ π
 exact ⟨K₀, K₁, bj, bj, π, r, q, ⟨k⟩, ⟨(Equivalence.congrLeft k.op).trans l.symm⟩⟩

/-- The canonical category-of-elements extension `(Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}` of a covariant
diagram `D₀ : C ⥤ Cat.{u, u}`. -/
def elementExtension {C : Type u} [SmallCategory C] (D₀ : C ⥤ Cat.{u, u}) :
    (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} where
  obj X := Cat.of (Grothendieck ((CategoryOfElements.π X).leftOp ⋙ D₀))
  map {X Y} f :=
    ({ obj := fun z ↦ ⟨op ((CategoryOfElements.map f).obj z.base.unop), z.fiber⟩
       map := fun m ↦ ⟨((CategoryOfElements.map f).map m.base.unop).op, m.fiber⟩
       map_id := fun _ ↦ Grothendieck.ext _ _ rfl (Category.id_comp _)
       map_comp := fun _ _ ↦ Grothendieck.ext _ _ rfl
         ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))) } :
      Grothendieck ((CategoryOfElements.π X).leftOp ⋙ D₀) ⥤
        Grothendieck ((CategoryOfElements.π Y).leftOp ⋙ D₀)).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ m ↦
    ((Grothendieck.ext _ _ rfl (Category.id_comp _)).trans (Category.comp_id m).symm).trans
      (Category.id_comp (m ≫ 𝟙 _)).symm))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
    ((Grothendieck.ext _ _ rfl (Category.id_comp _)).trans (Category.comp_id _).symm).trans
      (Category.id_comp _).symm))

private abbrev cJ := @elementExtension
private def fO {C : Type u} [ar C] (D₀ : C ⥤ Cat.{u, u}) (X : Cᵒᵖ ⥤ Type u) : a4 (az D₀ ⋙ aG) X ⥤
  ax ((aB X).leftOp ⋙ D₀) where
 obj a := ⟨op (ag X (op a.1.1) (yonedaEquiv a.hom)), a.1.2⟩
 map {a₁ a₂} m :=
  { base := aM (aA (ag X (op a₂.1.1) (yonedaEquiv a₂.hom)) (ag X (op a₁.1.1) (yonedaEquiv a₁.hom))
     m.1.1.op (by
      have hw := ac (ak (aa m) (op a₁.1.1)) (𝟙 a₁.1.1)
      have hw' : a₂.hom.app (op a₁.1.1) m.1.1 = yonedaEquiv a₁.hom := (bq (a₂.hom.app (op a₁.1.1))
        (au m.1.1).symm).trans hw
      have b := ac (a₂.hom.naturality m.1.1.op) (𝟙 a₂.1.1)
      have hn' : a₂.hom.app (op a₁.1.1) m.1.1 = X.map m.1.1.op (yonedaEquiv a₂.hom) :=
       (bq (a₂.hom.app (op a₁.1.1)) (av m.1.1).symm).trans b
      exact hn'.symm.trans hw'))
    fiber := m.1.2 }
 map_id _ := ay _ _ rfl (by dsimp; exact bl _ _)
 map_comp _ _ := ay _ _ rfl ((aw _ _ _).symm.trans (bq (· ≫ _) (bl _ _)))
private noncomputable def fP {C : Type u} [ar C] (D₀ : C ⥤ Cat.{u, u}) (X : Cᵒᵖ ⥤ Type u) :
 ax ((aB X).leftOp ⋙ D₀) ⥤ a4 (az D₀ ⋙ aG) X where
 obj z := a5 (Y := (⟨z.1.unop.1.unop, z.2⟩ : ax D₀)) (yonedaEquiv.symm z.1.unop.2)
 map {z1 z2} u := a6 ({ base := u.1.unop.1.unop, fiber := u.2 } :
    (⟨z1.1.unop.1.unop, z1.2⟩ : ax D₀) ⟶ ⟨z2.1.unop.1.unop, z2.2⟩)
   (yonedaEquiv.injective (by
    have a : yonedaEquiv (yoneda.map u.1.unop.1.unop ≫
     yonedaEquiv.symm z2.1.unop.2) = X.map u.1.unop.1 z2.1.unop.2 := by
     change (yonedaEquiv.symm z2.1.unop.2).app z1.1.unop.1 (𝟙 _ ≫ u.1.unop.1.unop) = _
     rw [au, yonedaEquiv_symm_app]; rfl
    exact a.trans (u.1.unop.2.trans (yonedaEquiv.apply_symm_apply z1.1.unop.2).symm)))
 map_id _ := a9 _ _ (ay _ _ rfl (au _))
 map_comp _ _ := a9 _ _ (ay _ _ rfl ((aw _ _ _).symm.trans (bq (· ≫ _) (bl _ _))))
private noncomputable def fQ {C : Type u} [ar C] (D₀ : C ⥤ Cat.{u, u}) :
 cg (az D₀ ⋙ aG) ≅ cJ D₀ :=
 al (fun X =>
   { hom := (tC (fO D₀ X)), inv := (tC (fP D₀ X))
     hom_inv_id := bN (ad (fun a => by
       rcases a with ⟨⟨c, d⟩, ⟨⟨⟩⟩, f⟩
       exact bq (a5 (Y := (⟨c, d⟩ : ax D₀))) (yonedaEquiv.symm_apply_apply f))
      (fun a₁ a₂ m => a9 _ _ (by
       rcases a₁ with ⟨⟨c₁, e⟩, ⟨⟨⟩⟩, D⟩; rcases a₂ with ⟨⟨c₂, l⟩, ⟨⟨⟩⟩, B⟩
       have A := du (π := az D₀ ⋙ aG) (bq (fun g : yoneda.obj c₁ ⟶ X =>
         a5 (S := az D₀ ⋙ aG) (Y := (⟨c₁, e⟩ : ax D₀)) g)
         (yonedaEquiv.symm_apply_apply D))
       have t := du (π := az D₀ ⋙ aG) (bq (fun g : yoneda.obj c₂ ⟶ X =>
         a5 (S := az D₀ ⋙ aG) (Y := (⟨c₂, l⟩ : ax D₀)) g)
         (yonedaEquiv.symm_apply_apply B)).symm
       exact ((au m.1).symm.trans (bq (· ≫ m.1) A.symm)).trans (bq (_ ≫ ·) ((av m.1).symm.trans
         (bq (m.1 ≫ ·) t.symm))))))
     inv_hom_id := bN (ad (fun z => by
       cases z with | mk z_b d => cases z_b with | op z_e => cases z_e with | @mk c x =>
       have s : yonedaEquiv (yonedaEquiv.symm x) = x := yonedaEquiv.apply_symm_apply x
       exact bq (fun y : X.obj c =>
        (⟨op (ag X c y), d⟩ : ax ((aB X).leftOp ⋙ D₀))) s)
      (fun r q u => by
       cases r with | mk r_b e => cases r_b with | op r_e => cases r_e with | @mk c₁ o => cases q with | mk q_b l => cases q_b with | op q_e => cases q_e with | @mk c₂ n =>
       have j : ∀ (i : X.obj c₁) (F : i = o) (h : X.obj c₂) (E : h = n) (v : (⟨op (ag X c₁ i), e⟩ :
         ax ((aB X).leftOp ⋙ D₀)) ⟶
         ⟨op (ag X c₂ h), l⟩)
        (w : (⟨op (ag X c₁ o), e⟩ : ax ((aB X).leftOp ⋙ D₀)) ⟶ ⟨op (ag X c₂ n), l⟩),
        (b : v.1.unop.1 = w.1.unop.1) →
        eqToHom (bq (fun k : c₂ ⟶ c₁ =>
         tO (D₀.map k.unop) e) b.symm) ≫ v.2 = w.2 →
        v = eqToHom (bq (fun y : X.obj c₁ =>
         (⟨op (ag X c₁ y), e⟩ : ax ((aB X).leftOp ⋙ D₀))) F) ≫ w ≫
         eqToHom (bq (fun y : X.obj c₂ =>
          (⟨op (ag X c₂ y), l⟩ :
           ax ((aB X).leftOp ⋙ D₀))) E.symm) := by
        rintro _ rfl _ rfl v w b p; rw [bm, bm, av, au]; exact ay _ _ (aL (Functor.Elements.hom_ext b)) p
       exact j _ (yonedaEquiv.apply_symm_apply o) _ (yonedaEquiv.apply_symm_apply n)
        ((fP D₀ X ⋙ fO D₀ X).map u) u rfl
        (au _))) })
  (fun {X Y} f => bN (ad (fun _ => rfl) (fun _ _ m => by
   let u := (fO D₀ Y).map ((a8 f).map m); let v := tM ((cJ D₀).map f) ((fO D₀ X).map m)
   have huv : u = v := ay u v (aL (Functor.Elements.hom_ext rfl)) (au _); change u = 𝟙 _ ≫ v ≫ 𝟙 _
   rw [av, au]; exact huv)))
private lemma fR {C : Type u} [ar C] (D₀ : C ⥤ Cat.{u, u}) (J : Type u) :
 PreservesColimitsOfShape (aP J) (cJ D₀) := by
 refine ⟨fun {M} => ⟨fun {s} hs => ⟨?_⟩⟩⟩
 have Q : ∀ c : Cᵒᵖ, IsColimit (((bM Cᵒᵖ (Type u)).obj c).mapCocone s) :=
  fun c => isColimitOfPreserves ((bM Cᵒᵖ (Type u)).obj c) hs
 have a : ∀ (c : Cᵒᵖ) (x : s.pt.obj c),
  ∃! p : (j : J) × (M.obj ⟨j⟩).obj c, (s.ι.app ⟨p.1⟩).app c p.2 = x := fun c x => by
  obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective (M ⋙ (bM Cᵒᵖ (Type u)).obj c) (Q c) x
  refine ⟨⟨j, y⟩, hy, ?_⟩; rintro ⟨j', y'⟩ a3
  let Y : Cocone (M ⋙ (bM Cᵒᵖ (Type u)).obj c) :=
   { pt := (k : J) × (M.obj ⟨k⟩).obj c
     ι :=
      { app := fun k => am fun w => Sigma.mk (β := fun k' => (M.obj ⟨k'⟩).obj c) k.as w
        naturality := fun {k1 k2} m => cN.{u} fun w => by
         cases k1 with | mk k1 =>
         cases k2 with | mk k2 =>
         have hk : k1 = k2 := m.eq; subst hk
         have K : m = 𝟙 (Discrete.mk k1) := fE _ _; subst K
         change Sigma.mk (β := fun k' => (M.obj ⟨k'⟩).obj c) k1
          (((M.map (𝟙 (Discrete.mk k1))).app c) w) = _
         rw [M.map_id]; rfl } }
  have h1 := ac ((Q c).fac Y ⟨j'⟩) y'; have h2 := ac ((Q c).fac Y ⟨j⟩) y
  exact h1.symm.trans ((bq ((Q c).desc Y) (a3.trans hy.symm)).trans h2)
 let o (j : J) (c : Cᵒᵖ) (y : (M.obj ⟨j⟩).obj c) (d : D₀.obj c.unop) :
  ax ((aB (M.obj ⟨j⟩)).leftOp ⋙ D₀) :=
  ⟨op (ag (M.obj ⟨j⟩) c y), d⟩
 let L (j : J) {c₁ c₂ : Cᵒᵖ} {R : (M.obj ⟨j⟩).obj c₁} {F : (M.obj ⟨j⟩).obj c₂}
  {n : D₀.obj c₁.unop} {A : D₀.obj c₂.unop} (m : c₂ ⟶ c₁)
  (K : (M.obj ⟨j⟩).map m F = R) (E : tO (D₀.map m.unop) n ⟶ A) :
  o j c₁ R n ⟶ o j c₂ F A :=
  ⟨(aA (ag (M.obj ⟨j⟩) c₂ F) (ag (M.obj ⟨j⟩) c₁ R) m K).op, E⟩
 let e (t : Cocone (M ⋙ cJ D₀)) (j : J) (c : Cᵒᵖ)
  (y : (M.obj ⟨j⟩).obj c) (d : D₀.obj c.unop) : t.pt :=
  tO (t.ι.app ⟨j⟩) (o j c y d)
 let g (t : Cocone (M ⋙ cJ D₀)) {c₁ c₂ : Cᵒᵖ} {n : D₀.obj c₁.unop} {A : D₀.obj c₂.unop}
  (p₁ : (j : J) × (M.obj ⟨j⟩).obj c₁) (p₂ : (j : J) × (M.obj ⟨j⟩).obj c₂)
  (m : c₂ ⟶ c₁) (E : tO (D₀.map m.unop) n ⟶ A)
  (W : (⟨p₂.1, (M.obj ⟨p₂.1⟩).map m p₂.2⟩ : (j : J) × (M.obj ⟨j⟩).obj c₁) = p₁) :
  e t p₁.1 c₁ p₁.2 n ⟶ e t p₂.1 c₂ p₂.2 A :=
  let D : ax ((aB (M.obj ⟨p₂.1⟩)).leftOp ⋙ D₀) ⥤ t.pt := (tF (t.ι.app ⟨p₂.1⟩))
  eqToHom (bq (fun q : (j : J) × (M.obj ⟨j⟩).obj c₁ => e t q.1 c₁ q.2 n) W.symm) ≫
   D.map (L p₂.1 m rfl E)
 have b : ∀ (t : Cocone (M ⋙ cJ D₀)) (j : J) {c₁ c₂ : Cᵒᵖ} {n : D₀.obj c₁.unop} {A : D₀.obj c₂.unop}
  (R : (M.obj ⟨j⟩).obj c₁) (F : (M.obj ⟨j⟩).obj c₂)
  (m : c₂ ⟶ c₁) (E : tO (D₀.map m.unop) n ⟶ A)
  (K : (M.obj ⟨j⟩).map m F = R)
  (W : (⟨j, (M.obj ⟨j⟩).map m F⟩ : (k : J) × (M.obj ⟨k⟩).obj c₁) = ⟨j, R⟩),
  g t ⟨j, R⟩ ⟨j, F⟩ m E W = ((tF (t.ι.app ⟨j⟩)) : ax ((aB (M.obj ⟨j⟩)).leftOp ⋙ D₀) ⥤ t.pt).map
    (L j m K E) := by
  rintro t j c₁ c₂ n A _ F m E rfl _; exact au _
 have h : ∀ {c₁ c₂ : Cᵒᵖ} {x1 : s.pt.obj c₁} {x2 : s.pt.obj c₂} (m : c₂ ⟶ c₁), s.pt.map m x2 = x1 →
  (⟨(a c₂ x2).choose.1, (M.obj ⟨(a c₂ x2).choose.1⟩).map m (a c₂ x2).choose.2⟩ :
   (j : J) × (M.obj ⟨j⟩).obj c₁) = (a c₁ x1).choose := fun {c₁ c₂ x1 x2} m K =>
  (a c₁ x1).choose_spec.2 _ (by
   have hn := ac ((s.ι.app ⟨(a c₂ x2).choose.1⟩).naturality m) (a c₂ x2).choose.2
   exact hn.trans ((bq (s.pt.map m) (a c₂ x2).choose_spec.1).trans K))
 let X (t : Cocone (M ⋙ cJ D₀)) :
  ax ((aB s.pt).leftOp ⋙ D₀) ⥤ t.pt :=
  { obj := fun z =>
     let p := (a z.1.unop.1 z.1.unop.2).choose
     e t p.1 z.1.unop.1 p.2 z.2
    map := fun u => g t _ _ u.1.unop.1 u.2 (h u.1.unop.1 u.1.unop.2)
    map_id := fun z => by
     let B : z ⟶ z := 𝟙 z; have V := h B.1.unop.1 B.1.unop.2; change g t _ _ B.1.unop.1 B.2 V = 𝟙 _
     generalize (a z.1.unop.1 z.1.unop.2).choose = p at V ⊢; rcases p with ⟨j, y⟩
     let c : Cᵒᵖ := z.1.unop.1
     have K : (M.obj ⟨j⟩).map (𝟙 c) y = y := by rw [(M.obj ⟨j⟩).map_id]; rfl
     refine (b t j y y (𝟙 c) B.2 K V).trans ?_
     let D : ax ((aB (M.obj ⟨j⟩)).leftOp ⋙ D₀) ⥤ t.pt := (tF (t.ι.app ⟨j⟩))
     have c1 : L j (𝟙 c) K B.2 = 𝟙 (o j c y z.2) := ay _ _ rfl (au _)
     exact (bq D.map c1).trans (zI D _)
    map_comp := fun {i l z3} u₁ u₂ => by
     have P := h u₁.1.unop.1 u₁.1.unop.2; have N := h u₂.1.unop.1 u₂.1.unop.2
     have r := h (u₁ ≫ u₂).1.unop.1 (u₁ ≫ u₂).1.unop.2
     change g t _ _ _ _ r = g t _ _ _ _ P ≫ g t _ _ _ _ N
     generalize (a i.1.unop.1 i.1.unop.2).choose = p₁ at P r
     generalize (a l.1.unop.1 l.1.unop.2).choose = p₂ at P N
     generalize (a z3.1.unop.1 z3.1.unop.2).choose = p3 at N r
     rcases p3 with ⟨j, y3⟩; subst N; subst P
     have a2 : (M.obj ⟨j⟩).map (u₂.1.unop.1 ≫ u₁.1.unop.1) y3 =
      (M.obj ⟨j⟩).map u₁.1.unop.1 ((M.obj ⟨j⟩).map u₂.1.unop.1 y3) := by
      rw [(M.obj ⟨j⟩).map_comp]; rfl
     let D : ax ((aB (M.obj ⟨j⟩)).leftOp ⋙ D₀) ⥤ t.pt := (tF (t.ι.app ⟨j⟩))
     refine (b t j _ y3 _ _ a2 r).trans ?_
     refine Eq.trans ?_ (bs (· ≫ ·) (b t j _ _ _ _ rfl rfl).symm (b t j _ _ _ _ rfl rfl).symm)
     refine Eq.trans ?_ (zC D _ _)
     exact bq D.map (ay _ _ rfl ((aw _ _ _).symm.trans (bq (· ≫ _) (bl _ _)))) }
 exact
  { desc := fun t => (tC (X t))
    fac := fun t ⟨j⟩ => bN (ad (fun z => by
      have W : (⟨j, z.1.unop.2⟩ : (k : J) × (M.obj ⟨k⟩).obj z.1.unop.1) =
       (a z.1.unop.1 ((s.ι.app ⟨j⟩).app z.1.unop.1 z.1.unop.2)).choose :=
       (a _ _).choose_spec.2 ⟨j, z.1.unop.2⟩ rfl
      exact bq (fun q : (k : J) × (M.obj ⟨k⟩).obj z.1.unop.1 =>
        e t q.1 z.1.unop.1 q.2 z.2) W.symm)
     (fun i l u => by
      have c0 : (⟨j, i.1.unop.2⟩ : (k : J) × (M.obj ⟨k⟩).obj i.1.unop.1) =
       (a i.1.unop.1 ((s.ι.app ⟨j⟩).app i.1.unop.1 i.1.unop.2)).choose :=
       (a _ _).choose_spec.2 ⟨j, i.1.unop.2⟩ rfl
      have b2 : (⟨j, l.1.unop.2⟩ : (k : J) × (M.obj ⟨k⟩).obj l.1.unop.1) =
       (a l.1.unop.1 ((s.ι.app ⟨j⟩).app l.1.unop.1 l.1.unop.2)).choose :=
       (a _ _).choose_spec.2 ⟨j, l.1.unop.2⟩ rfl
      have b1 := h (x1 := (s.ι.app ⟨j⟩).app i.1.unop.1 i.1.unop.2)
       (x2 := (s.ι.app ⟨j⟩).app l.1.unop.1 l.1.unop.2) u.1.unop.1
       (by
        have hn := ac (zN (s.ι.app ⟨j⟩) u.1.unop.1) l.1.unop.2
        exact hn.symm.trans (bq ((s.ι.app ⟨j⟩).app i.1.unop.1) u.1.unop.2))
      let D : ax ((aB (M.obj ⟨j⟩)).leftOp ⋙ D₀) ⥤ t.pt := (tF (t.ι.app ⟨j⟩))
      have H : ∀ (p₁ : (k : J) × (M.obj ⟨k⟩).obj i.1.unop.1)
       (e1 : (⟨j, i.1.unop.2⟩ : (k : J) × (M.obj ⟨k⟩).obj i.1.unop.1) = p₁)
       (p₂ : (k : J) × (M.obj ⟨k⟩).obj l.1.unop.1)
       (e2 : (⟨j, l.1.unop.2⟩ : (k : J) × (M.obj ⟨k⟩).obj l.1.unop.1) = p₂)
       (G : (⟨p₂.1, (M.obj ⟨p₂.1⟩).map u.1.unop.1 p₂.2⟩ :
        (k : J) × (M.obj ⟨k⟩).obj i.1.unop.1) = p₁)
       (o1 : e t p₁.1 i.1.unop.1 p₁.2 i.2 = D.obj i)
       (o2 : D.obj l = e t p₂.1 l.1.unop.1 p₂.2 l.2),
       g t p₁ p₂ u.1.unop.1 u.2 G = eqToHom o1 ≫ D.map u ≫ eqToHom o2 := by
       rintro _ rfl _ rfl G _ _
       exact ((b t j _ _ _ _ u.1.unop.2 G).trans (av (D.map u)).symm).trans
        (au (D.map u ≫ 𝟙 _)).symm
      exact H _ c0 _ b2 b1 _ _))
    uniq := fun t Z a0 => bN (ad (fun z => by
      let p := (a z.1.unop.1 z.1.unop.2).choose
      have W : (s.ι.app ⟨p.1⟩).app z.1.unop.1 p.2 = z.1.unop.2 :=
       (a z.1.unop.1 z.1.unop.2).choose_spec.1
      let z0 : ax ((aB (M.obj ⟨p.1⟩)).leftOp ⋙ D₀) := o p.1 z.1.unop.1 p.2 z.2
      have hz : tO ((cJ D₀).map (s.ι.app ⟨p.1⟩)) z0 = z := bq (fun x : s.pt.obj z.1.unop.1 =>
        (⟨op (ag s.pt z.1.unop.1 x), z.2⟩ : ax ((aB s.pt).leftOp ⋙ D₀))) W
      exact (bq Z.toFunctor.obj hz.symm).trans (bq (fun ρ => ρ.toFunctor.obj z0) (a0 ⟨p.1⟩)))
     (fun i l u => by
      cases i with | mk i_b n => cases i_b with | op i_e => cases i_e with | @mk c₁ x1 => cases l with | mk l_b A => cases l_b with | op l_e => cases l_e with | @mk c₂ x2 =>
      have H : ∀ (T : s.pt.obj c₁) (S : s.pt.obj c₂) (m : c₂ ⟶ c₁) (E : tO (D₀.map m.unop) n ⟶ A)
       (v : (⟨op (ag s.pt c₁ T), n⟩ : ax ((aB s.pt).leftOp ⋙ D₀)) ⟶ ⟨op (ag s.pt c₂ S), A⟩)
       (U : m = v.1.unop.1)
       (a1 : eqToHom (bq (fun k : c₂ ⟶ c₁ =>
        tO (D₀.map k.unop) n) U.symm) ≫ E = v.2)
       (p₁ : (k : J) × (M.obj ⟨k⟩).obj c₁) (e1 : (s.ι.app ⟨p₁.1⟩).app c₁ p₁.2 = T)
       (p₂ : (k : J) × (M.obj ⟨k⟩).obj c₂) (e2 : (s.ι.app ⟨p₂.1⟩).app c₂ p₂.2 = S)
       (G : (⟨p₂.1, (M.obj ⟨p₂.1⟩).map m p₂.2⟩ : (k : J) × (M.obj ⟨k⟩).obj c₁) = p₁)
       (o1 : Z.toFunctor.obj ⟨op (ag s.pt c₁ T), n⟩ = e t p₁.1 c₁ p₁.2 n)
       (o2 : e t p₂.1 c₂ p₂.2 A = Z.toFunctor.obj ⟨op (ag s.pt c₂ S), A⟩),
       Z.toFunctor.map v = eqToHom o1 ≫ g t p₁ p₂ m E G ≫ eqToHom o2 := by
       rintro _ _ m E v U a1 _ e1 ⟨j, F⟩ rfl rfl o1 o2; dsimp at e1; subst e1
       let u0 : o j c₁ ((M.obj ⟨j⟩).map m F) n ⟶ o j c₂ F A := L j m rfl E
       have hu : (tF ((cJ D₀).map (s.ι.app ⟨j⟩))).map u0 = v := ay _ _ (aL (Functor.Elements.hom_ext U)) a1
       exact ((bq Z.toFunctor.map hu.symm).trans (fA (a0 ⟨j⟩) u0)).trans
        (bq (fun k => eqToHom o1 ≫ k ≫ eqToHom o2) (b t j _ _ _ _ rfl rfl).symm)
      exact H x1 x2 u.1.unop.1 u.2 u rfl (au _) _ (a c₁ x1).choose_spec.1 _ (a c₂ x2).choose_spec.1
       (h u.1.unop.1 u.1.unop.2) _ _)) }

/-- **Theorem 5(2)** (Category-of-elements extensions of covariant `D₀ : C ⥤ Cat.{u, u}` and
refutation of the naive formula `(Grothendieck (yoneda ⋙ D))ᵒᵖ ⥤ Type u`). -/
theorem elementExtension_presheaf_and_naive_conjecture_false :
    (∀ {C : Type u} [SmallCategory C] (D₀ : C ⥤ Cat.{u, u}),
      let π : Grothendieck D₀ ⥤ (Cᵒᵖ ⥤ Type u) := Grothendieck.forget D₀ ⋙ yoneda
      Nonempty (displayedFamilial π ≅ elementExtension D₀) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) (elementExtension D₀)) ∧
      IsPresheafCategory.{u} (PresheafGrothendieck (elementExtension D₀)) ∧
      (∃ Φ : PresheafGrothendieck (elementExtension D₀) ≌ ((Collage C π)ᵒᵖ ⥤ Type u),
        IsFibredEquivalence (PresheafGrothendieck.proj (elementExtension D₀))
          (collageRestrict C π) Φ)) ∧
    (let C := Discrete PUnit.{u + 1}
     let D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} :=
       (evaluation Cᵒᵖ (Type u)).obj (op ⟨PUnit.unit⟩) ⋙ discreteCatFunctor
     PreservesColimitsOfSize.{u, u} D ∧
     PreservesLimitsOfSize.{u, u} D ∧
     IsPresheafCategory.{u} (PresheafGrothendieck D) ∧
     ¬ Nonempty (PresheafGrothendieck D ≌ ((Grothendieck (yoneda ⋙ D))ᵒᵖ ⥤ Type u))) := by
 refine ⟨fun {C _} D₀ => ?_, ?_⟩
 · let π : ax D₀ ⥤ (Cᵒᵖ ⥤ Type u) := az D₀ ⋙ aG; let d : cg π ≅ cJ D₀ := fQ D₀
   obtain ⟨c, ⟨l⟩⟩ : ∃ c : cc (cg π) ≌ cc (cJ D₀), cd (ca (cg π)) (ca (cJ D₀)) c := eo (fD π d)
   obtain ⟨i, ⟨n⟩⟩ := collage_presheaf_fibredEquivalence C π
   refine ⟨⟨d⟩, fR D₀, ⟨cf C π, bj, ⟨c.symm.trans i⟩⟩, ⟨c.symm.trans i, ⟨al
     (fun R => n.app _ ≪≫ (l.app _).symm ≪≫ (ca (cJ D₀)).mapIso (c.4.app R))
     (fun z =>
      let h1 := n.hom.naturality (c.2.map z); let h2 := l.inv.naturality (c.2.map z)
      let h3 := bq cb (c.4.hom.naturality z)
      (aw _ _ _).symm.trans (((bq (· ≫ _) h1).trans (aw _ _ _)).trans ((bq (_ ≫ ·)
        ((aw _ _ _).symm.trans (((bq (· ≫ _) h2).trans (aw _ _ _)).trans (bq (_ ≫ ·) h3)))).trans
       ((bq (_ ≫ ·) (aw _ _ _).symm).trans (aw _ _ _).symm))))⟩⟩⟩
 · let C := aP PUnit.{u + 1}; let T : (Cᵒᵖ ⥤ Type u) ⥤ Type u := (bM Cᵒᵖ (Type u)).obj (op ⟨⟨⟩⟩)
   let D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} := T ⋙ cv
   have q : discreteCatFunctor.{u} ⊣ Cat.objects.{u, u} := fG
   have _ : PreservesColimitsOfSize.{u, u} discreteCatFunctor.{u} := q.leftAdjoint_preservesColimits
   have e : PreservesColimitsOfSize.{u, u} D := bj
   have _ : PreservesLimitsOfSize.{u, u} discreteCatFunctor.{u} :=
    ⟨fun {J _} => ⟨fun {M} => ⟨fun {s} hs => ⟨
     let h : Cone (M ⋙ discreteCatFunctor.{u}) → Cone M := fun t =>
      { pt := t.pt
        π :=
         { app := fun j => am fun x => (tO (t.π.app j) x).as
           naturality := fun {_ j2} w => cN.{u} (fun x =>
            (bq (fun F : t.pt ⟶ bO (aP (M.obj j2)) =>
             (F.toFunctor.obj x).as) (t.w w)).symm) } }
     { lift := fun t =>
        (
         { obj := fun x => ⟨hs.lift (h t) x⟩
           map := fun {x1 x2} m => Discrete.eqToHom (by
            have N : ∀ j : J, (s.π.app j) (hs.lift (h t) x1) =
             (s.π.app j) (hs.lift (h t) x2) := fun j =>
             (ac (hs.fac (h t) j) x1).trans ((((tF (t.π.app j)).map m).eq).trans
               (ac (hs.fac (h t) j) x2).symm)
            have S : am (fun _ : PUnit.{u + 1} => hs.lift (h t) x1) =
             am (fun _ : PUnit.{u + 1} => hs.lift (h t) x2) :=
             hs.hom_ext fun j => cN.{u} (fun _ => N j)
            exact ac S ⟨⟩)
           map_id := fun _ => fE _ _
           map_comp := fun _ _ => fE _ _ } : t.pt ⥤ aP s.pt).toCatHom
       fac := fun t j => bN (ad (fun x => aO (show (s.π.app j) (hs.lift (h t) x) = _ from
         ac (hs.fac (h t) j) x))
        (fun _ _ _ => fE _ _))
       uniq := fun t z K => bN (ad (fun x => aO (ac
         (hs.uniq (h t) (am fun y : t.pt => (z.toFunctor.obj y).as) fun j =>
          cN.{u} (fun y =>
           bq (fun F : t.pt ⟶ bO (aP (M.obj j)) =>
            (F.toFunctor.obj y).as) (K j))) x))
        (fun _ _ _ => fE _ _)) }⟩⟩⟩⟩
   have r : PreservesLimitsOfSize.{u, u} D := bj
   let π : aP PUnit.{u + 1} ⥤ (Cᵒᵖ ⥤ Type u) := aN fun _ => yoneda.obj ⟨⟨⟩⟩
   have k : cA T := ⟨PUnit.{u + 1}, fun _ => yoneda.obj ⟨⟨⟩⟩, ⟨al (fun X => aJ
      { toFun := fun ⟨_, f⟩ => yonedaEquiv f, invFun := fun x => ⟨⟨⟩, yonedaEquiv.symm x⟩
        left_inv := fun ⟨⟨⟩, f⟩ => bu rfl (bw (yonedaEquiv.symm_apply_apply f))
        right_inv := fun x => yonedaEquiv.apply_symm_apply x })
     (fun g => cN.{u} (fun ⟨_, f⟩ => rfl))⟩⟩
   have hP : IsPresheafCategory.{u} (cc D) :=
    (discrete_presheafGrothendieck_iff_familiallyRepresentable T).2 k
   refine ⟨e, r, hP, fun ⟨Z⟩ => ?_⟩
   have L : Subsingleton (Karoubi (ax (aG ⋙ D))) := ⟨fun P Q => by
     have p : ∀ a b : ax (aG ⋙ D), a = b := fun a b => by
      rcases a with ⟨⟨⟨⟩⟩, ⟨⟨⟨⟩⟩⟩⟩; rcases b with ⟨⟨⟨⟩⟩, ⟨⟨⟨⟩⟩⟩⟩; rfl
     have W : P.X = Q.X := p P.X Q.X; cases P with | mk PX Pp _ =>
     cases Q with | mk QX Qp _ =>
     dsimp at W; subst W; have hp : Pp = Qp := ay _ _ (bB _ _) (fE _ _)
     subst hp; rfl⟩
   let hT : IsTerminal ((ai Cᵒᵖ).obj PUnit.{u + 1}) := IsTerminal.ofUniqueHom
     (fun _ => { app := fun _ => am fun _ => ⟨⟩ })
     (fun _ _ => aj (funext fun _ => cN.{u} (fun _ => rfl)))
   obtain ⟨i, _⟩ := collage_presheaf_fibredEquivalence C π
   let o : cl D :=
    { Idx := aP PUnit.{u + 1}, arity := π
      equiv := fun X =>
       { functor :=
          { obj := fun a => Discrete.mk (yonedaEquiv a.hom)
            map := fun {a₁ a₂} m => Discrete.eqToHom (by
             rcases a₁ with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, V⟩; rcases a₂ with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, U⟩
             have hm : m.1 = 𝟙 (Discrete.mk PUnit.unit) := fE _ _; have hw := aa m
             rw [hm, π.map_id, au] at hw
             exact bq yonedaEquiv hw.symm)
            map_id := fun _ => fE _ _, map_comp := fun _ _ => fE _ _ }
         inverse := aN fun x =>
          a5 (Y := Discrete.mk PUnit.unit) (yonedaEquiv.symm x : π.obj (Discrete.mk PUnit.unit) ⟶ X)
         unitIso := al (fun a => by
           rcases a with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩
           exact a7 (bF _) (by
            change π.map (𝟙 _) ≫ yonedaEquiv.symm (yonedaEquiv f) = f
            rw [π.map_id, au, aI]))
          (fun _ => a9 _ _ (fE _ _))
         counitIso := al (fun ⟨x⟩ => Discrete.eqToIso (yonedaEquiv.apply_symm_apply x))
          (fun _ => fE _ _) }
      mapIso := fun {_ _} _ => al (fun _ => bF _) (fun _ => fE _ _), mapIso_id := fun _ _ => fE _ _
      mapIso_comp := fun {_ _ _} _ _ _ => fE _ _ }
   obtain ⟨c, _⟩ := eo o
   obtain ⟨A⟩ := (presheaf_equivalence_iff_karoubi_equivalence
    (cf C π) (ax (aG ⋙ D))).1 ⟨i.symm.trans (c.trans Z)⟩
   let H : Karoubi (cf C π) := (toKaroubi _).obj ⟨Sum.inl ⟨⟨⟩⟩⟩
   let G : Karoubi (cf C π) := (toKaroubi _).obj ⟨Sum.inr ⟨⟨⟩⟩⟩
   have E : A.1.obj G = A.1.obj H := bB _ _
   let B : G ≅ H := A.3.app G ≪≫ A.2.mapIso (bp E) ≪≫ (A.3.app H).symm; cases B.hom.f

/-- The generating relation for the connected-components functor `CospanPi0` on presheaves over
`Limits.WalkingCospan`. -/
inductive CospanRel (X : WalkingCospanᵒᵖ ⥤ Type u) :
    X.obj (op .left) ⊕ X.obj (op .right) →
    X.obj (op .left) ⊕ X.obj (op .right) → Prop
  | glue (s : X.obj (op .one)) :
      CospanRel X (Sum.inl (X.map WalkingCospan.Hom.inl.op s))
        (Sum.inr (X.map WalkingCospan.Hom.inr.op s))

/-- The set of connected components (pushout `X(left) ⊔_{X(one)} X(right)`) of a presheaf `X :
Limits.WalkingCospanᵒᵖ ⥤ Type u`. -/
def CospanPi0 (X : WalkingCospanᵒᵖ ⥤ Type u) : Type u :=
  Quot (CospanRel X)

/-- Functorial action of `cospanPi0Functor` on a natural transformation `f : X ⟶ Y`. -/
def cospanPi0Map {X Y : WalkingCospanᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    CospanPi0 X → CospanPi0 Y :=
  Quot.lift
    (Sum.elim
      (fun a ↦ Quot.mk (CospanRel Y) (Sum.inl (f.app (op .left) a)))
      (fun b ↦ Quot.mk (CospanRel Y) (Sum.inr (f.app (op .right) b))))
    (fun _ _ h ↦
      CospanRel.casesOn h fun s ↦
        (congrArg (fun a ↦ Quot.mk (CospanRel Y) (Sum.inl a))
          (ConcreteCategory.congr_hom (f.naturality WalkingCospan.Hom.inl.op) s)).trans
          ((Quot.sound (CospanRel.glue (f.app (op .one) s))).trans
            (congrArg (fun b ↦ Quot.mk (CospanRel Y) (Sum.inr b))
              (ConcreteCategory.congr_hom
                (f.naturality WalkingCospan.Hom.inr.op) s).symm)))

/-- The covariant connected-components functor `(Limits.WalkingCospanᵒᵖ ⥤ Type u) ⥤ Type u`. -/
def cospanPi0Functor : (WalkingCospanᵒᵖ ⥤ Type u) ⥤ Type u where
  obj := CospanPi0
  map f := TypeCat.ofHom (cospanPi0Map f)
  map_id _ := ConcreteCategory.hom_ext _ _
    (Quot.ind fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl))
  map_comp _ _ := ConcreteCategory.hom_ext _ _
    (Quot.ind fun x ↦ Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- The discrete connected-components diagram `(Limits.WalkingCospanᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}`
sending a span `X` to `Cat.of (Discrete (CospanPi0 X))`. -/
def cospanPi0Cat : (WalkingCospanᵒᵖ ⥤ Type u) ⥤ Cat.{u, u} :=
  cospanPi0Functor.{u} ⋙ discreteCatFunctor.{u}

private abbrev cK := @CospanPi0
private lemma fS {d c : Type u} (f : d ⟶ c) :
 cs (tF (discreteCatFunctor.map f)) := fun ⟨a⟩ _ m =>
 ⟨⟨Discrete.mk a, aO (m.eq).symm, 𝟙 (Discrete.mk a), fE _ _⟩, fun ⟨_⟩ ⟨_⟩ _ _ b α' _ _ =>
   ⟨aO (b.eq.trans α'.eq.symm), fE _ _⟩⟩
private instance fU : ar (ULift.{u} b9) where
 Hom a b := ULift.{u} (a.down ⟶ b.down); id a := ULift.up (𝟙 a.down)
 comp f g := ULift.up (f.down ≫ g.down)
private noncomputable def fV : WalkingCospanᵒᵖ ⥤ (ULift.{u} b9)ᵒᵖ where
 obj c := op (ULift.up c.unop)
 map {c₁ c₂} m := @aM (ULift.{u} b9) _ (ULift.up c₂.unop) (ULift.up c₁.unop) (ULift.up m.unop)
 map_id _ := rfl; map_comp _ _ := rfl
private noncomputable def fW : (ULift.{u} b9)ᵒᵖ ⥤ WalkingCospanᵒᵖ where
 obj c := op c.unop.down; map m := m.unop.down.op; map_id _ := rfl; map_comp _ _ := rfl
private noncomputable def fX : ((ULift.{u} b9)ᵒᵖ ⥤ Type u) ≌ (WalkingCospanᵒᵖ ⥤ Type u) where
 functor := (Functor.whiskeringLeft _ _ (Type u)).obj fV.{u}
 inverse := (Functor.whiskeringLeft _ _ (Type u)).obj fW.{u}
 unitIso := al (fun X => bF X) (fun b => (av b).trans (au b).symm)
 counitIso := al (fun Y => bF Y) (fun a => (av a).trans (au a).symm)
 functor_unitIso_comp X := au (𝟙 (fV.{u} ⋙ X))
private noncomputable def fY : cc (fX.{u}.functor ⋙ cospanPi0Cat.{u}) ≌ cc cospanPi0Cat.{u} where
 functor :=
  { obj := fun Q => ⟨fX.{u}.functor.obj Q.1, Q.2⟩, map := fun g => ⟨fX.{u}.functor.map g.1, g.2⟩
    map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
 inverse :=
  { obj := fun P => ⟨fX.{u}.inverse.obj P.1, P.2⟩, map := fun f => ⟨fX.{u}.inverse.map f.1, f.2⟩
    map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
 unitIso := al (fun Q => bF Q) (fun g => (av g).trans (au g).symm)
 counitIso := al (fun P => bF P) (fun f => (av f).trans (au f).symm); functor_unitIso_comp _ := av _

/-- Cocontinuous counterexample refuting the naive cocontinuity expectation. -/
theorem cospanPi0Cat_preservesColimits_not_presheafCategory :
    cospanPi0Cat.{u}.IsLeftAdjoint ∧
    PreservesColimitsOfSize.{u, u} cospanPi0Cat.{u} ∧
    (∀ X : WalkingCospanᵒᵖ ⥤ Type u, IsIdempotentComplete (cospanPi0Cat.{u}.obj X)) ∧
    (∀ ⦃X Y : WalkingCospanᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsStrictDiscreteFibration (cospanPi0Cat.{u}.map f).toFunctor) ∧
    Nonempty (uliftYoneda.{u} ⋙ cospanPi0Cat.{u} ≅
      (Functor.const WalkingCospan).obj (Cat.of (Discrete PUnit.{u + 1}))) ∧
    ¬ IsPresheafCategory.{u} (PresheafGrothendieck cospanPi0Cat.{u}) := by
 let k : Type u ⥤ (WalkingCospanᵒᵖ ⥤ Type u) :=
  { obj := fun S => (ai WalkingCospanᵒᵖ).obj S, map := fun g => { app := fun _ => g } }
 have E : cospanPi0Functor.{u} ⊣ k := aK
  { homEquiv := fun X S =>
     { toFun := fun h =>
        let M : ∀ c : WalkingCospan, X.obj (op c) → S
         | .left => fun a => h (Quot.mk _ (Sum.inl a))
         | .right => fun b => h (Quot.mk _ (Sum.inr b))
         | .one => fun s => h (Quot.mk _ (Sum.inl (X.map WalkingCospan.Hom.inl.op s)))
        { app := fun c => am (M c.unop)
          naturality := fun {_ _} m => cN.{u} (fun x => by
           have hnat : ∀ {a₁ a₂ : WalkingCospan} (mw : a₂ ⟶ a₁)
            (z : X.obj (op a₁)), M a₂ (X.map mw.op z) = M a₁ z := by
            rintro a _ (_ | (_ | _)) z
            · change M a (X.map (𝟙 (op a)) z) = M a z; rw [X.map_id]; rfl
            · rfl
            · exact bq h (bz (CospanRel.glue z)).symm
           exact hnat m.unop x) }
       invFun := fun w => am (Quot.lift (bP (w.app (op .left)) (w.app (op .right))) (fun _ _ h => by
         cases h with | glue s =>
         have hl := ac (w.naturality WalkingCospan.Hom.inl.op) s
         have Q := ac (w.naturality WalkingCospan.Hom.inr.op) s
         exact hl.trans Q.symm))
       left_inv := fun h => cN.{u} (Quot.ind (by rintro (_ | _) <;> rfl))
       right_inv := fun w => aj (funext fun c => cN.{u} (fun x => by
        rcases c with ⟨_ | _⟩
        · exact ac (w.naturality WalkingCospan.Hom.inl.op) x
        · rename_i p; cases p <;> rfl)) }
    homEquiv_naturality_left_symm := fun _ _ =>
     cN.{u} (Quot.ind (by rintro (_ | _) <;> rfl))
    homEquiv_naturality_right := fun _ _ =>
     aj (funext fun c => by rcases c with ⟨_ | _ | _⟩ <;> rfl) }
 have D : discreteCatFunctor.{u} ⊣ Cat.objects.{u, u} := fG
 have B : cospanPi0Cat.{u} ⊣ (Cat.objects.{u, u} ⋙ k) := E.comp D
 have n : ∀ c : WalkingCospan,
  bD (cK (uliftYoneda.{u}.obj c) ≃ PUnit.{u + 1}) :=
  fun c => by
   let r : cK (uliftYoneda.{u}.obj c) := match c with
    | .left => Quot.mk _ (Sum.inl (ULift.up (𝟙 WalkingCospan.left)))
    | .right => Quot.mk _ (Sum.inr (ULift.up (𝟙 WalkingCospan.right)))
    | .one => Quot.mk _ (Sum.inl (ULift.up WalkingCospan.Hom.inl))
   have L : ∀ q : cK (uliftYoneda.{u}.obj c), q = r := by
    cases c with
    | none =>
     refine Quot.ind ?_; rintro (f | g)
     · have hf : f = ULift.up WalkingCospan.Hom.inl := by
        rcases f with ⟨_ | _⟩; rfl
       rw [hf]
     · have hg : g = ULift.up WalkingCospan.Hom.inr := by
        rcases g with ⟨_ | _⟩; rfl
       rw [hg]
       have J := bz (CospanRel.glue (X := uliftYoneda.{u}.obj .one)
        (ULift.up (𝟙 WalkingCospan.one)))
       have hL : (uliftYoneda.{u}.obj .one).map WalkingCospan.Hom.inl.op
        (ULift.up (𝟙 WalkingCospan.one)) = ULift.up WalkingCospan.Hom.inl :=
        br ULift.up (av WalkingCospan.Hom.inl)
       have hR : (uliftYoneda.{u}.obj .one).map WalkingCospan.Hom.inr.op
        (ULift.up (𝟙 WalkingCospan.one)) = ULift.up WalkingCospan.Hom.inr :=
        br ULift.up (av WalkingCospan.Hom.inr)
       rw [hL, hR] at J; exact J.symm
    | some p =>
     cases p <;> refine Quot.ind ?_ <;> rintro (f | g)
     · have hf : f = ULift.up (𝟙 WalkingCospan.left) := by
        rcases f with ⟨_ | _⟩; rfl
       rw [hf]
     · exact nomatch (g.down : WalkingCospan.right ⟶ WalkingCospan.left)
     · exact nomatch (f.down : WalkingCospan.left ⟶ WalkingCospan.right)
     · have hg : g = ULift.up (𝟙 WalkingCospan.right) := by
        rcases g with ⟨_ | _⟩; rfl
       rw [hg]
   exact ⟨
    { toFun := fun _ => ⟨⟩, invFun := fun _ => r, left_inv := fun q => (L q).symm
      right_inv := fun ⟨⟩ => rfl }⟩
 have H : bD (uliftYoneda.{u} ⋙ cospanPi0Cat.{u} ≅
  (ai WalkingCospan).obj (bO (aP PUnit.{u + 1}))) :=
  ⟨al (fun c =>
    let e := (n c).some
    { hom := (tC (aN fun q => Discrete.mk (e q))), inv := (tC (aN fun p => Discrete.mk (e.symm p)))
      hom_inv_id := bN (ad (fun ⟨q⟩ => aO (e.symm_apply_apply q)) (fun _ _ _ => fE _ _))
      inv_hom_id := bN (ad (fun ⟨p⟩ => aO (e.apply_symm_apply p)) (fun _ _ _ => fE _ _)) })
   (fun _ => bN (ad (fun ⟨_⟩ => rfl) (fun _ _ _ => fE _ _)))⟩
 refine ⟨⟨Cat.objects ⋙ k, ⟨B⟩⟩, B.leftAdjoint_preservesColimits, fun X => f7 (cK X),
  fun _ _ f => fS (cospanPi0Functor.map f),
  H, fun hP => ?_⟩
 have R : IsPresheafCategory.{u} (cc
  ((fX.{u}.functor ⋙ cospanPi0Functor.{u}) ⋙ discreteCatFunctor.{u})) := by
  obtain ⟨K, _, ⟨Z⟩⟩ := hP; exact ⟨K, bj, ⟨fY.{u}.trans Z⟩⟩
 obtain ⟨I, W, ⟨y⟩⟩ := (discrete_presheafGrothendieck_iff_familiallyRepresentable
  (fX.{u}.functor ⋙ cospanPi0Functor.{u})).1 R
 let A : I → (WalkingCospanᵒᵖ ⥤ Type u) := fun i =>
  fX.{u}.functor.obj (W i)
 let d : cw A ≅ cospanPi0Functor.{u} := al (fun Y => (aJ
   { toFun := fun p : (i : I) × (A i ⟶ Y) =>
      (⟨p.1, fX.{u}.inverse.map p.2⟩ : (i : I) × (W i ⟶ fX.{u}.inverse.obj Y))
     invFun := fun q => ⟨q.1, fX.{u}.functor.map q.2⟩, left_inv := fun _ => rfl
     right_inv := fun _ => rfl }).trans (y.app (fX.{u}.inverse.obj Y)))
  (fun {_ _} g => cN.{u} (fun p => ac (y.hom.naturality (fX.{u}.inverse.map g))
   ⟨p.1, fX.{u}.inverse.map p.2⟩))
 let T : WalkingCospanᵒᵖ ⥤ Type u := k.obj PUnit.{u + 1}
 have t : ∀ q : cK T, q = Quot.mk _ (Sum.inl ⟨⟩) := Quot.ind (by
  rintro (⟨⟩ | ⟨⟩)
  · rfl
  · exact (bz (CospanRel.glue (X := T) ⟨⟩)).symm)
 let o : I := (d.inv.app T (Quot.mk _ (Sum.inl ⟨⟩))).1
 have l : ∀ i : I, i = o := fun i => by
  let N : A i ⟶ T := { app := fun _ => am fun _ => ⟨⟩ }
  have G : d.inv.app T (d.hom.app T ⟨i, N⟩) = ⟨i, N⟩ := ac (d.hom_inv_id_app T) ⟨i, N⟩
  rw [t (d.hom.app T ⟨i, N⟩)] at G; exact (bq Sigma.fst G).symm
 let U : ∀ X : WalkingCospanᵒᵖ ⥤ Type u, (A o ⟶ X) ≃ cK X := fun X =>
  { toFun := fun f => d.hom.app X ⟨o, f⟩
    invFun := fun q =>
     let p := d.inv.app X q
     eqToHom (bq A (l p.1).symm) ≫ p.2
    left_inv := fun f => by
     have G : d.inv.app X (d.hom.app X ⟨o, f⟩) = ⟨o, f⟩ := ac (d.hom_inv_id_app X) ⟨o, f⟩
     dsimp; rw [G]; exact au f
    right_inv := fun q => by
     have G : d.hom.app X (d.inv.app X q) = q := ac (d.inv_hom_id_app X) q
     have C : (⟨o, eqToHom (bq A (l (d.inv.app X q).1).symm) ≫
      (d.inv.app X q).2⟩ : (i : I) × (A i ⟶ X)) = d.inv.app X q := by
      rcases d.inv.app X q with ⟨i, g⟩; have hi : i = o := l i; subst hi; exact bu rfl (bw (au g))
     dsimp; rw [C, G] }
 let j : WalkingCospanᵒᵖ ⥤ Type u :=
  { obj := fun c =>
     match c.unop with
     | .left => PUnit.{u + 1}
     | .right => PUnit.{u + 1}
     | .one => PEmpty.{u + 1}
    map := fun {c₁ c₂} m =>
     match c₁, c₂, m with
     | ⟨.left⟩, ⟨.left⟩, _ => 𝟙 _
     | ⟨.right⟩, ⟨.right⟩, _ => 𝟙 _
     | ⟨.one⟩, ⟨.one⟩, _ => 𝟙 _
     | op .one, op .left, _ => am fun e => bA e
     | op .one, op .right, _ => am fun e => bA e
    map_id := fun c => by rcases c with ⟨_ | _ | _⟩ <;> rfl
    map_comp := fun {c₁ c₂ V} m₁ m₂ => by
     rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩; rcases V with ⟨V⟩
     rcases m₁ with ⟨m₁⟩; rcases m₂ with ⟨m₂⟩
     exact cN.{u} fun x => by
      cases m₁ with
      | id =>
       cases m₂ with
       | id => rcases c₁ with _ | (_ | _) <;> rfl
       | term p => cases p <;> exact bA x
      | term p => cases p <;> exact bA x }
 have F : Subsingleton (A o ⟶ j) := ⟨fun w β => aj (funext fun c => cN.{u} (fun x => by
   rcases c with ⟨_ | p⟩
   · exact bA (w.app (op .one) x)
   · cases p <;> exact bB _ _))⟩
 let qL : cK j := Quot.mk _ (Sum.inl ⟨⟩); let qR : cK j := Quot.mk _ (Sum.inr ⟨⟩)
 have r : qL ≠ qR := fun h => by
  let P : cK j → Bool := Quot.lift (bP (fun _ => false) (fun _ => true))
   (fun _ _ Q => by cases Q with | glue s => exact bA s)
  exact Bool.noConfusion (bq P h)
 exact r ((U j).symm.injective (bB _ _))

/-- **Corollary of Theorem 5(3)** (Universe-polymorphic disproof of the naive cocontinuity
conjecture): it is false that for every `u`-small category `C` and every `u`-small-colimit
preserving diagram `D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}`, `PresheafGrothendieck D` is a `u`-small
presheaf category. -/
theorem not_cocontinuous_implies_isPresheafCategory :
    ¬ ∀ (C : Type u) [SmallCategory C] (D : (Cᵒᵖ ⥤ Type u) ⥤ Cat.{u, u}),
        PreservesColimitsOfSize.{u, u} D →
          IsPresheafCategory.{u} (PresheafGrothendieck D) := by
 intro h
 have _ : PreservesColimitsOfSize.{u, u} fX.{u}.functor :=
  fX.{u}.toAdjunction.leftAdjoint_preservesColimits
 have _ : PreservesColimitsOfSize.{u, u} cospanPi0Cat.{u} :=
  cospanPi0Cat_preservesColimits_not_presheafCategory.{u}.2.1
 obtain ⟨K, _, ⟨a⟩⟩ := h (ULift.{u} b9) (fX.{u}.functor ⋙ cospanPi0Cat.{u}) bj
 exact cospanPi0Cat_preservesColimits_not_presheafCategory.{u}.2.2.2.2.2
  ⟨K, bj, ⟨fY.{u}.symm.trans a⟩⟩

/-- The two-object direct category `HomBipartite X` with `Hom false true = X`, identity
endomorphisms, and empty `Hom true false`. -/
inductive HomBipartite (X : Type u) : Type u
  | src : HomBipartite X
  | tgt : HomBipartite X

/-- Small-category structure on `HomBipartite X`. -/
instance instSmallCategoryHomBipartite (X : Type u) : SmallCategory (HomBipartite X) where
  Hom
    | .src, .src => PUnit
    | .src, .tgt => X
    | .tgt, .src => PEmpty
    | .tgt, .tgt => PUnit
  id
    | .src => PUnit.unit
    | .tgt => PUnit.unit
  comp {a b c} f g :=
    match a, b, c, f, g with
    | .src, .src, .src, _, _ => PUnit.unit
    | .src, .src, .tgt, _, x => x
    | .src, .tgt, .tgt, x, _ => x
    | .tgt, .tgt, .tgt, _, _ => PUnit.unit
    | .tgt, .src, _, f, _ => PEmpty.elim f
    | _, .tgt, .src, _, g => PEmpty.elim g
  id_comp {a b} f :=
    match a, b, f with
    | .src, .src, .unit => rfl
    | .src, .tgt, _ => rfl
    | .tgt, .tgt, .unit => rfl
    | .tgt, .src, f => PEmpty.elim f
  comp_id {a b} f :=
    match a, b, f with
    | .src, .src, .unit => rfl
    | .src, .tgt, _ => rfl
    | .tgt, .tgt, .unit => rfl
    | .tgt, .src, f => PEmpty.elim f
  assoc {a b c d} f g h :=
    match a, b, c, d, f, g, h with
    | .src, .src, .src, .src, _, _, _ => rfl
    | .src, .src, .src, .tgt, _, _, _ => rfl
    | .src, .src, .tgt, .tgt, _, _, _ => rfl
    | .src, .tgt, .tgt, .tgt, _, _, _ => rfl
    | .tgt, .tgt, .tgt, .tgt, _, _, _ => rfl
    | .tgt, .src, _, _, f, _, _ => PEmpty.elim f
    | _, .tgt, .src, _, _, g, _ => PEmpty.elim g
    | _, _, .tgt, .src, _, _, h => PEmpty.elim h

/-- The diagram `Type u ⥤ Cat.{u, u}` sending `X` to `Cat.of (HomBipartite X)`. -/
def homBipartiteCat : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (HomBipartite X)
  map {X Y} f :=
    ({ obj := fun a ↦ match a with | .src => .src | .tgt => .tgt
       map := fun {a b} m ↦
         match a, b, m with
         | .src, .src, _ => PUnit.unit
         | .src, .tgt, x => f x
         | .tgt, .tgt, _ => PUnit.unit
         | .tgt, .src, m => PEmpty.elim m
       map_id := fun a ↦ HomBipartite.casesOn a rfl rfl
       map_comp := fun {a b c} m₁ m₂ ↦
         match a, b, c, m₁, m₂ with
         | .src, .src, .src, _, _ => rfl
         | .src, .src, .tgt, _, _ => rfl
         | .src, .tgt, .tgt, _, _ => rfl
         | .tgt, .tgt, .tgt, _, _ => rfl
         | .tgt, .src, _, m₁, _ => PEmpty.elim m₁
         | _, .tgt, .src, _, m₂ => PEmpty.elim m₂ } :
      HomBipartite X ⥤ HomBipartite Y).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun a ↦ HomBipartite.casesOn a rfl rfl)
    (fun a b m ↦
      match a, b, m with
      | .src, .src, .unit => rfl
      | .src, .tgt, _ => rfl
      | .tgt, .tgt, .unit => rfl
      | .tgt, .src, m => PEmpty.elim m))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun a ↦ HomBipartite.casesOn a rfl rfl)
    (fun a b m ↦
      match a, b, m with
      | .src, .src, .unit => rfl
      | .src, .tgt, _ => rfl
      | .tgt, .tgt, .unit => rfl
      | .tgt, .src, m => PEmpty.elim m))

private abbrev cL := @HomBipartite

/-- The unordered-pairs endofunctor `Sym2 : Type u ⥤ Type u`. -/
def sym2TypeFunctor : Type u ⥤ Type u where
  obj := Sym2
  map f := TypeCat.ofHom (Sym2.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ (congrFun Sym2.map_id')
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦ (@Sym2.map_map _ _ _ g f z).symm

/-- The discrete unordered-pairs diagram `Type u ⥤ Cat.{u, u}` sending `X` to `Cat.of (Discrete
(Sym2 X))`. -/
def sym2DiscreteCat : Type u ⥤ Cat.{u, u} :=
  sym2TypeFunctor.{u} ⋙ discreteCatFunctor.{u}

/-- The covariant finite-subsets endofunctor `Finset : Type u ⥤ Type u`. -/
noncomputable def finsetTypeFunctor : Type u ⥤ Type u where
  obj := Finset
  map {X Y} f := TypeCat.ofHom fun s ↦ @Finset.image X Y (Classical.decEq Y) f s
  map_id X := ConcreteCategory.hom_ext _ _ fun s ↦
    let _ := Classical.decEq X; s.image_id
  map_comp {_ Y Z} f g := ConcreteCategory.hom_ext _ _ fun s ↦
    let _ := Classical.decEq Y; let _ := Classical.decEq Z
    (s.image_image (g := g) (f := f)).symm

/-- The discrete covariant finite-subsets diagram `Type u ⥤ Cat.{u, u}` sending `X` to `Cat.of
(Discrete (Finset X))`. -/
noncomputable def finsetDiscreteCat : Type u ⥤ Cat.{u, u} :=
  finsetTypeFunctor.{u} ⋙ discreteCatFunctor.{u}

/-- The action groupoid `(X × X) // ℤ₂` of ordered pairs under coordinate swap. -/
structure Z2SquareGroupoid (X : Type u) : Type u where
  pair : X × X

/-- Action of `Bool` (as `ℤ₂`) on `X × X` by coordinate swap (`false` = id, `true` = swap). -/
def z2SwapAct {X : Type u} (b : Bool) (p : X × X) : X × X :=
  Bool.casesOn b p p.swap

/-- Small-category (action-groupoid) structure on `Z2SquareGroupoid X`. -/
instance instSmallCategoryZ2SquareGroupoid (X : Type u) :
    SmallCategory (Z2SquareGroupoid X) where
  Hom p q := ULift.{u} { b : Bool // z2SwapAct b p.pair = q.pair }
  id _ := ULift.up ⟨false, rfl⟩
  comp f g := ULift.up ⟨xor f.down.1 g.down.1,
    (Bool.casesOn
      (motive := fun b₁ ↦ ∀ b₂, z2SwapAct (xor b₁ b₂) _ = z2SwapAct b₂ (z2SwapAct b₁ _))
      f.down.1 (fun b₂ ↦ Bool.casesOn b₂ rfl rfl)
      (fun b₂ ↦ Bool.casesOn b₂ rfl (Prod.swap_swap _).symm) g.down.1).trans
      ((congrArg (z2SwapAct g.down.1) f.down.2).trans g.down.2)⟩
  id_comp f := congr_arg ULift.up (Subtype.ext (Bool.false_xor f.down.1))
  comp_id f := congr_arg ULift.up (Subtype.ext (Bool.xor_false f.down.1))
  assoc f g h := congr_arg ULift.up (Subtype.ext (Bool.xor_assoc f.down.1 g.down.1 h.down.1))

/-- The `ℤ₂`-action-groupoid diagram `Type u ⥤ Cat.{u, u}` sending `X` to `Cat.of
(Z2SquareGroupoid X)`. -/
def z2ActionGroupoidCat : Type u ⥤ Cat.{u, u} where
  obj X := Cat.of (Z2SquareGroupoid X)
  map {X Y} f :=
    ({ obj := fun p ↦ ⟨(f p.pair.1, f p.pair.2)⟩
       map := fun {p _} m ↦ ULift.up ⟨m.down.1,
         (Bool.casesOn (motive := fun b ↦
           z2SwapAct b (f p.pair.1, f p.pair.2) =
             (f (z2SwapAct b p.pair).1, f (z2SwapAct b p.pair).2)) m.down.1 rfl rfl).trans
           (congrArg (fun r : X × X ↦ (f r.1, f r.2)) m.down.2)⟩
       map_id := fun _ ↦ rfl
       map_comp := fun _ _ ↦ rfl } : Z2SquareGroupoid X ⥤ Z2SquareGroupoid Y).toCatHom
  map_id _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ m ↦ congr_arg ULift.up (Subtype.ext
      ((Bool.xor_false m.down.1).symm.trans (Bool.false_xor (xor m.down.1 false)).symm))))
  map_comp _ _ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ m ↦ congr_arg ULift.up (Subtype.ext
      ((Bool.xor_false m.down.1).symm.trans (Bool.false_xor (xor m.down.1 false)).symm))))

private abbrev cM := @Z2SquareGroupoid
private structure fZ : Type u where
 unit : PUnit.{u + 1}
private instance g4 : ar fZ.{u} where
 Hom _ _ := ULift.{u} Bool; id _ := ULift.up false; comp a b := ULift.up (xor a.down b.down)
 id_comp a := br ULift.up (Bool.false_xor a.down); comp_id a := br ULift.up (Bool.xor_false a.down)
 assoc a b c := br ULift.up (Bool.xor_assoc a.down b.down c.down)
private lemma g5 (G : Type u ⥤ Type u) (l : bD (Unique (G.obj PUnit.{u + 1})))
 (N : bD (G.obj (ULift.{u} Bool) ≃ Fin 3)) :
 ¬ cA G := by
 rintro ⟨I, A, ⟨d⟩⟩; have _ : Unique (G.obj PUnit.{u + 1}) := l.some
 let o : G.obj (ULift.{u} Bool) ≃ Fin 3 := N.some; let j : I := (d.inv.app PUnit.{u + 1} default).1
 have D : ∀ i : I, i = j := fun i => by
  let f : A i ⟶ PUnit.{u + 1} := am fun _ => ⟨⟩
  have h := ac (d.hom_inv_id_app PUnit.{u + 1}) ⟨i, f⟩
  have s : d.hom.app PUnit.{u + 1} ⟨i, f⟩ = default := bB _ _
  exact (bq Sigma.fst ((bq (d.inv.app PUnit.{u + 1}) s).symm.trans h)).symm
 let b : (A j → ULift.{u} Bool) ≃ Fin 3 :=
  { toFun := fun f => o (d.hom.app (ULift.{u} Bool) ⟨j, am f⟩)
    invFun := fun k =>
     let p := d.inv.app (ULift.{u} Bool) (o.symm k)
     fun a => p.2 (eqToHom (bq A (D p.1).symm) a)
    left_inv := fun f => funext fun a => by
     dsimp only; rw [aI]
     have h : d.inv.app (ULift.{u} Bool) (d.hom.app (ULift.{u} Bool) ⟨j, am f⟩) = ⟨j, am f⟩ :=
      ac (d.hom_inv_id_app (ULift.{u} Bool)) ⟨j, am f⟩
     rw [h]; rfl
    right_inv := fun k => by
     have E : (⟨j, am fun a => (d.inv.app (ULift.{u} Bool) (o.symm k)).2
      (eqToHom (bq A (D (d.inv.app (ULift.{u} Bool) (o.symm k)).1).symm) a)⟩ :
      (i : I) × (A i ⟶ ULift.{u} Bool)) = d.inv.app (ULift.{u} Bool) (o.symm k) := by
      rcases d.inv.app (ULift.{u} Bool) (o.symm k) with ⟨i, g⟩; have K : i = j := D i; subst K; rfl
     have B : d.hom.app (ULift.{u} Bool) (d.inv.app (ULift.{u} Bool) (o.symm k)) = o.symm k :=
      ac (d.inv_hom_id_app (ULift.{u} Bool)) (o.symm k)
     exact (bq (fun z => o (d.hom.app (ULift.{u} Bool) z)) E).trans
      ((bq o B).trans (o.apply_symm_apply k)) }
 by_cases hemp : IsEmpty (A j)
 · have : b.symm 0 = b.symm 1 := funext fun a => bC (hemp.false a)
   exact absurd (b.symm.injective this) (by omega)
 · have y : bD (A j) := ⟨Classical.choice (not_isEmpty_iff.1 hemp)⟩; obtain ⟨t⟩ := y
   by_cases hsub : ∀ a : A j, a = t
   · let V : A j → ULift.{u} Bool := fun _ => ULift.up false
     let U : A j → ULift.{u} Bool := fun _ => ULift.up true
     have q : ∀ f : A j → ULift.{u} Bool, f = V ∨ f = U := fun f => by
      rcases hf : f t with ⟨_ | _⟩
      · left; exact funext fun a => by rw [hsub a, hf]
      · right; exact funext fun a => by rw [hsub a, hf]
     have n := q (b.symm 0); have l := q (b.symm 1); have m := q (b.symm 2)
     rcases n with n | n <;> rcases l with l | l <;> rcases m with m | m
     · exact absurd (b.symm.injective (n.trans l.symm)) (by omega)
     · exact absurd (b.symm.injective (n.trans l.symm)) (by omega)
     · exact absurd (b.symm.injective (n.trans m.symm)) (by omega)
     · exact absurd (b.symm.injective (l.trans m.symm)) (by omega)
     · exact absurd (b.symm.injective (l.trans m.symm)) (by omega)
     · exact absurd (b.symm.injective (n.trans m.symm)) (by omega)
     · exact absurd (b.symm.injective (n.trans l.symm)) (by omega)
     · exact absurd (b.symm.injective (n.trans l.symm)) (by omega)
   · have r : ∃ a₁ : A j, a₁ ≠ t := by
      by_contra h; exact hsub fun a => Classical.byContradiction fun L => h ⟨a, L⟩
     obtain ⟨a₁, C⟩ := r; let _ : bK (A j) := bi (A j)
     let c : Fin 4 → (A j → ULift.{u} Bool) := fun k a =>
      if a = t then ULift.up (if k.val % 2 = 1 then true else false)
      else if a = a₁ then ULift.up (if k.val / 2 = 1 then true else false)
      else ULift.up false
     have e : Function.Injective (fun k : Fin 4 => b (c k)) := fun x w J => by
      have hf := b.injective J; have n := bq (fun f => (f t).down) hf
      have l := bq (fun f => (f a₁).down) hf
      simp only [c, if_true, if_neg C] at n l
      have H : x.val % 2 = w.val % 2 := by
       by_cases p1 : x.val % 2 = 1 <;> by_cases p2 : w.val % 2 = 1
       · omega
       · rw [if_pos p1, if_neg p2] at n; cases n
       · rw [if_neg p1, if_pos p2] at n; cases n
       · omega
      have F : x.val / 2 = w.val / 2 := by
       by_cases p1 : x.val / 2 = 1 <;> by_cases p2 : w.val / 2 = 1
       · omega
       · rw [if_pos p1, if_neg p2] at l; cases l
       · rw [if_neg p1, if_pos p2] at l; cases l
       · omega
      exact Fin.ext (by omega)
     have T : b (c 0) ≠ b (c 1) := fun h => absurd (e h) (by omega)
     have S : b (c 0) ≠ b (c 2) := fun h => absurd (e h) (by omega)
     have R : b (c 0) ≠ b (c 3) := fun h => absurd (e h) (by omega)
     have Q : b (c 1) ≠ b (c 2) := fun h => absurd (e h) (by omega)
     have P : b (c 1) ≠ b (c 3) := fun h => absurd (e h) (by omega)
     have M : b (c 2) ≠ b (c 3) := fun h => absurd (e h) (by omega)
     omega
private lemma g6 : IsPresheafCategory.{u} (Type u) := ⟨aP PUnit.{u + 1}, bj, ⟨
   { functor :=
      { obj := fun X => (ai _).obj X, map := fun f => { app := fun _ => f } }
     inverse := (bM _ (Type u)).obj (op ⟨⟨⟩⟩), unitIso := bF _
     counitIso := al (fun P => al (fun ⟨⟨⟨⟩⟩⟩ => bF _) (fun {k1 a} m => by
        rcases k1 with ⟨⟨⟨⟩⟩⟩; rcases a with ⟨⟨⟨⟩⟩⟩; have b : m = 𝟙 _ := bB _ _
        subst b; simp))
      (fun _ => aj (funext fun ⟨⟨⟨⟩⟩⟩ => rfl)) }⟩⟩
private lemma g7 (G : Type u ⥤ Type u) : IsPresheafCategory.{u} (cc (G ⋙ cv)) ↔
  cA G := by
 let hT : aU PUnit.{u + 1} := bY (fun _ => am fun _ => ⟨⟩) (fun _ _ => cN.{u} (fun _ => rfl))
 have d := (presheafGrothendieck_arbitrary_base_iff (G ⋙ cv)).1; have c := f8 hT G
 refine ⟨fun g => c.2 ⟨eM (fun X => f7 (G.obj X)) (d.1 g).2.some⟩, fun hF => ?_⟩
 obtain ⟨P⟩ := c.1 hF; obtain ⟨e, _⟩ := presheafGrothendieck_karoubi_fibredEquivalence (G ⋙ cv)
 refine d.2 ⟨g6, ?_⟩
 let b : ∀ X : Type u, (G ⋙ cv).obj X ≌ ((G ⋙ cv) ⋙ ch).obj X := fun X =>
   have _ : aq ((G ⋙ cv).obj X) := f7 (G.obj X)
   eH
 exact ⟨{
  Idx := P.Idx, arity := P.arity, equiv := fun X => (P.4 X).trans (b X)
  mapIso := fun {_ _} f => al (fun a => (toKaroubi _).mapIso ((P.5 f).app a))
   (fun m => ap _ _ ((P.5 f).hom.naturality m))
  mapIso_id := fun _ _ => ap _ _ (fE _ _)
  mapIso_comp := fun {_ _ _} _ _ _ => ap _ _ (fE _ _) }⟩
private lemma g8 {T : Type u} (hT : IsTerminal T) : (ct homBipartiteCat.{u} hT).IsRightAdjoint := by
 let G (U : Over (bO (homBipartiteCat.{u}.obj T))) : Type u :=
  { p : (a : U.1) × (b : U.1) × (a ⟶ b) // (tF U.hom).obj p.1 = .src ∧ tO U.hom p.2.1 = .tgt }
 let B (U : Over (bO (homBipartiteCat.{u}.obj T))) : G U → G U → Prop := fun p q =>
   (∃ (a b c : U.1) (m₁ : a ⟶ b) (m₂ : b ⟶ c) (l : tO U.hom a = .src) (hb : tO U.hom b = .src)
    (C : tO U.hom c = .tgt),
    p = ⟨⟨a, c, m₁ ≫ m₂⟩, l, C⟩ ∧ q = ⟨⟨b, c, m₂⟩, hb, C⟩) ∨
   (∃ (a b c : U.1) (m₁ : a ⟶ b) (m₂ : b ⟶ c) (l : tO U.hom a = .src) (hb : tO U.hom b = .tgt)
    (C : tO U.hom c = .tgt),
    p = ⟨⟨a, c, m₁ ≫ m₂⟩, l, C⟩ ∧ q = ⟨⟨a, b, m₁⟩, l, hb⟩)
 let M : Over (bO (homBipartiteCat.{u}.obj T)) ⥤ Type u :=
  { obj := fun U => Quot (B U)
    map := fun {U1 U2} θ => am (Quot.lift (fun p => Quot.mk (B U2)
      ⟨⟨θ.1.toFunctor.obj p.1.1, θ.1.toFunctor.obj p.1.2.1, θ.1.toFunctor.map p.1.2.2⟩,
       (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj p.1.1) (aE θ)).trans p.2.1,
       (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj p.1.2.1) (aE θ)).trans p.2.2⟩)
     (fun _ _ h => by
      rcases h with ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩ | ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩
      · exact bz (Or.inl ⟨_, _, _, θ.1.toFunctor.map m₁, θ.1.toFunctor.map m₂,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj a) (aE θ)).trans l,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj b) (aE θ)).trans hb,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj c) (aE θ)).trans C,
         bt (bu rfl (bw (bu rfl (bw (θ.1.toFunctor.map_comp m₁ m₂))))), rfl⟩)
      · exact bz (Or.inr ⟨_, _, _, θ.1.toFunctor.map m₁, θ.1.toFunctor.map m₂,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj a) (aE θ)).trans l,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj b) (aE θ)).trans hb,
         (bq (fun E : U1.1 ⟶ _ => E.toFunctor.obj c) (aE θ)).trans C,
         bt (bu rfl (bw (bu rfl (bw (θ.1.toFunctor.map_comp m₁ m₂))))), rfl⟩)))
    map_id := fun _ => cN.{u} (Quot.ind fun _ => rfl)
    map_comp := fun _ _ => cN.{u} (Quot.ind fun _ => rfl) }
 let d {X : Type u} (s : cL T) : cL X := match s with | .src => .src | .tgt => .tgt
 have n : ∀ {Z : Type u} (_ : (HomBipartite.tgt : cL Z) ⟶ HomBipartite.src),
  False := fun g => bA g
 let i (U : Over (bO (homBipartiteCat.{u}.obj T))) {X : Type u}
  (f : Quot (B U) ⟶ X) {a b : U.1} (m : a ⟶ b) (s1 s2 : cL T)
  (l : tO U.hom a = s1) (hb : tO U.hom b = s2) :
  (d s1 : cL X) ⟶ d s2 :=
  match s1, s2, l, hb with
  | .src, .src, _, _ => ⟨⟩
  | .src, .tgt, l, hb => f (Quot.mk (B U) ⟨⟨a, b, m⟩, l, hb⟩)
  | .tgt, .src, l, hb => bC (n (eqToHom l.symm ≫ tM U.hom m ≫ eqToHom hb))
  | .tgt, .tgt, _, _ => ⟨⟩
 let F (U : Over (bO (homBipartiteCat.{u}.obj T))) {X : Type u}
  (f : M.obj U ⟶ X) : U ⟶ (ct homBipartiteCat.{u} hT).obj X :=
  aD (
    { obj := fun a => d (tO U.hom a), map := fun m => i U f m _ _ rfl rfl
      map_id := fun a => by
       have hg : ∀ (s : cL T) (l : tO U.hom a = s),
        i U f (𝟙 a) s s l l = 𝟙 (d s) := by rintro (_ | _) _ <;> rfl
       exact hg _ rfl
      map_comp := fun {a b c} m₁ m₂ => by
       have hg : ∀ (t r N : cL T) (l : tO U.hom a = t) (hb : tO U.hom b = r) (C : tO U.hom c = N),
        i U f (m₁ ≫ m₂) t N l C =
         i U f m₁ t r l hb ≫ i U f m₂ r N hb C := by
        rintro (_ | _) (_ | _) (_ | _) l hb C
        · rfl
        · exact bq f (bz (Or.inl ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩))
        · exact bC (n (eqToHom hb.symm ≫ tM U.hom m₂ ≫ eqToHom C))
        · exact bq f (bz (Or.inr ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩))
        · exact bC (n (eqToHom l.symm ≫ tM U.hom m₁ ≫ eqToHom hb))
        · exact bC (n (eqToHom l.symm ≫ tM U.hom m₁ ≫ eqToHom hb))
        · exact bC (n (eqToHom hb.symm ≫ tM U.hom m₂ ≫ eqToHom C))
        · rfl
       exact hg _ _ _ rfl rfl rfl } : U.1 ⥤ cL X).toCatHom
   (by
    have L : ∀ x y : T, x = y := fun x y =>
     ac (hT.hom_ext (am fun _ : PUnit.{u + 1} => x) (am fun _ : PUnit.{u + 1} => y)) ⟨⟩
    have A : ∀ a : U.1, tO (homBipartiteCat.{u}.map (hT.from X))
      (d (X := X) (tO U.hom a)) = tO U.hom a :=
     fun a => by cases tO U.hom a <;> rfl
    refine bN (ad A (fun a b m => ?_))
    have hg : ∀ (t r : cL T) (l : tO U.hom a = t) (hb : tO U.hom b = r) (Q : t ⟶ r)
     (J : tO (homBipartiteCat.{u}.map (hT.from X)) (d (X := X) t) = t)
     (H : tO (homBipartiteCat.{u}.map (hT.from X)) (d (X := X) r) = r),
     tM (homBipartiteCat.{u}.map (hT.from X)) (i U f m t r l hb) =
      eqToHom J ≫ Q ≫ eqToHom H.symm := by
     rintro (_ | _) (_ | _) _ _ Q _ _
     · rfl
     · exact L _ _
     · exact bC (n Q)
     · rfl
    exact hg _ _ rfl rfl (tM U.hom m) (A a) (A b))
 have k : ∀ {U : Over (bO (homBipartiteCat.{u}.obj T))} {X : Type u}
  (e : U ⟶ (ct homBipartiteCat.{u} hT).obj X)
  {a : U.1}, tO U.hom a = .src → e.1.toFunctor.obj a = .src :=
  fun {_ X} e {a} l => by
   have hw := (bq (fun E => E.toFunctor.obj a) (aE e)).trans l
   have hw' : tO (homBipartiteCat.{u}.map (hT.from X)) (e.1.toFunctor.obj a) = .src := hw
   cases hx : (e.1.toFunctor.obj a : cL X)
   · rfl
   · rw [hx] at hw'; cases hw'
 have j : ∀ {U : Over (bO (homBipartiteCat.{u}.obj T))} {X : Type u}
  (e : U ⟶ (ct homBipartiteCat.{u} hT).obj X)
  {b : U.1}, tO U.hom b = .tgt → e.1.toFunctor.obj b = .tgt :=
  fun {_ X} e {b} hb => by
   have hw := (bq (fun E => E.toFunctor.obj b) (aE e)).trans hb
   have hw' : tO (homBipartiteCat.{u}.map (hT.from X)) (e.1.toFunctor.obj b) = .tgt := hw
   cases hx : (e.1.toFunctor.obj b : cL X)
   · rw [hx] at hw'; cases hw'
   · rfl
 let D (U : Over (bO (homBipartiteCat.{u}.obj T))) {X : Type u}
  (e : U ⟶ (ct homBipartiteCat.{u} hT).obj X) : M.obj U ⟶ X :=
  am (Quot.lift (fun ⟨⟨a, b, m⟩, l, hb⟩ =>
    (eqToHom (k e l).symm ≫ e.1.toFunctor.map m ≫ eqToHom (j e hb) :
     (HomBipartite.src : cL X) ⟶ HomBipartite.tgt))
   (fun _ _ h => by
    rcases h with ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩ | ⟨a, b, c, m₁, m₂, l, hb, C, rfl, rfl⟩
    · have w := k e l; have o := k e hb; have K := j e C
      change (eqToHom w.symm ≫ e.1.toFunctor.map (m₁ ≫ m₂) ≫ eqToHom K :
       (HomBipartite.src : cL X) ⟶ HomBipartite.tgt) =
       eqToHom o.symm ≫ e.1.toFunctor.map m₂ ≫ eqToHom K
      have W : (eqToHom w.symm ≫ e.1.toFunctor.map m₁ ≫ eqToHom o :
       (HomBipartite.src : cL X) ⟶ HomBipartite.src) =
       𝟙 (HomBipartite.src : cL X) := rfl
      have h1' : eqToHom w.symm ≫ e.1.toFunctor.map m₁ = eqToHom o.symm := by
       have P : eqToHom o ≫ eqToHom o.symm = 𝟙 _ := (bl _ _).trans (bm _ _)
       exact (((bq (eqToHom w.symm ≫ ·) ((av (e.1.toFunctor.map m₁)).symm.trans
         ((bq _ P.symm).trans (aw _ _ _).symm))).trans
        (aw _ _ _).symm).trans (bq (· ≫ eqToHom o.symm) W)).trans
        (au _)
      exact (bq (fun z => eqToHom w.symm ≫ z ≫ eqToHom K) (e.1.toFunctor.map_comp m₁ m₂)).trans
       ((aw (e.1.toFunctor.map m₁) _ _).symm ▸
        (aw (eqToHom w.symm) (e.1.toFunctor.map m₁) _).symm.trans
         (bq (· ≫ (e.1.toFunctor.map m₂ ≫ eqToHom K)) h1'))
    · have w := k e l; have o := j e hb; have K := j e C
      change (eqToHom w.symm ≫ e.1.toFunctor.map (m₁ ≫ m₂) ≫ eqToHom K :
       (HomBipartite.src : cL X) ⟶ HomBipartite.tgt) =
       eqToHom w.symm ≫ e.1.toFunctor.map m₁ ≫ eqToHom o
      have V : (eqToHom o.symm ≫ e.1.toFunctor.map m₂ ≫ eqToHom K :
       (HomBipartite.tgt : cL X) ⟶ HomBipartite.tgt) =
       𝟙 (HomBipartite.tgt : cL X) := rfl
      have h2' : e.1.toFunctor.map m₂ ≫ eqToHom K = eqToHom o := by
       have P : eqToHom o ≫ eqToHom o.symm = 𝟙 _ := (bl _ _).trans (bm _ _)
       exact (((au _).symm.trans ((bq (· ≫ _) P.symm).trans (aw _ _ _))).trans
        (bq (eqToHom o ≫ ·) V)).trans (av _)
      exact (bq (fun z => eqToHom w.symm ≫ z ≫ eqToHom K) (e.1.toFunctor.map_comp m₁ m₂)).trans
       (bq (eqToHom w.symm ≫ ·) ((aw (e.1.toFunctor.map m₁) _ _).trans
         (bq (e.1.toFunctor.map m₁ ≫ ·) h2')))))
 exact ⟨M, ⟨aK
  { homEquiv := fun U X =>
     { toFun := F U, invFun := D U
       left_inv := fun f => cN.{u} (Quot.ind fun ⟨⟨a, b, m⟩, l, hb⟩ => by
        have hg : ∀ (t r : cL T) (w : tO U.hom a = t)
         (o : tO U.hom b = r) (S : t = .src) (R : r = .tgt)
         (J : d (X := X) t = .src) (H : d (X := X) r = .tgt),
         (eqToHom J.symm ≫ i U f m t r w o ≫ eqToHom H :
          (HomBipartite.src : cL X) ⟶ HomBipartite.tgt) =
         f (Quot.mk (B U) ⟨⟨a, b, m⟩, w.trans S, o.trans R⟩) := by
         rintro _ _ w o rfl rfl J H; dsimp only [d] at J H; simp only [bm, au, av]; rfl
        exact hg _ _ rfl rfl l hb (k (F U f) l) (j (F U f) hb))
       right_inv := fun e => by
        have A : ∀ a : U.1, d (X := X) (tO U.hom a) = e.1.toFunctor.obj a := fun a => by
         rcases h : tO U.hom a with _ | _
         · exact (k e h).symm
         · exact (j e h).symm
        refine aC (bN (ad A (fun a b m => ?_)))
        have hg : ∀ (t r : cL T) (w : tO U.hom a = t) (o : tO U.hom b = r)
         (J : d (X := X) t = e.1.toFunctor.obj a)
         (H : d (X := X) r = e.1.toFunctor.obj b),
         i U (D U e) m t r w o =
          eqToHom J ≫ e.1.toFunctor.map m ≫ eqToHom H.symm := by
         rintro (_ | _) (_ | _) w o _ _
         · rfl
         · rfl
         · exact bC (n (eqToHom w.symm ≫ tM U.hom m ≫ eqToHom o))
         · rfl
        exact hg _ _ rfl rfl (A a) (A b) }
    homEquiv_naturality_left_symm := fun _ _ =>
     cN.{u} (Quot.ind fun ⟨⟨_, _, _⟩, _, _⟩ => rfl)
    homEquiv_naturality_right := fun {U Y Z} f g => by
     have A : ∀ a : U.1, d (X := Z) (tO U.hom a) = tO (homBipartiteCat.{u}.map g)
       (d (X := Y) (tO U.hom a)) :=
      fun a => by cases tO U.hom a <;> rfl
     refine aC (bN (ad A (fun a b m => ?_)))
     have hg : ∀ (t r : cL T) (w : tO U.hom a = t) (o : tO U.hom b = r) (J : d (X := Z) t =
       tO (homBipartiteCat.{u}.map g) (d (X := Y) t))
      (H : d (X := Z) r =
       tO (homBipartiteCat.{u}.map g) (d (X := Y) r)),
      i U (f ≫ g) m t r w o = eqToHom J ≫ tM (homBipartiteCat.{u}.map g)
        (i U f m t r w o) ≫ eqToHom H.symm := by
      rintro (_ | _) (_ | _) w o _ _
      · rfl
      · exact (av _).symm.trans (au _).symm
      · exact bC (n (eqToHom w.symm ≫ tM U.hom m ≫ eqToHom o))
      · rfl
     exact hg _ _ rfl rfl (A a) (A b) }⟩⟩
private lemma g9 : PreservesFilteredColimitsOfSize.{u, u} homBipartiteCat.{u} :=
 ⟨fun J _ _ => ⟨fun {M} => ⟨fun {s} hs => ⟨by
  let o : J := IsFiltered.nonempty.some
  let i : ∀ {Z : Type u}, Bool → cL Z := fun b => if b then .tgt else .src
  have g : ∀ (t : Cocone (M ⋙ homBipartiteCat.{u})) (j : J) (b : Bool),
   tO (t.ι.app j) (i b) = tO (t.ι.app o) (i b) := fun t j b => by
   have L := bq (fun n : homBipartiteCat.obj (M.obj j) ⟶ t.pt =>
    n.toFunctor.obj (i b)) (t.w (ba j o)).symm
   have W := bq (fun n : homBipartiteCat.obj (M.obj o) ⟶ t.pt =>
    n.toFunctor.obj (i b)) (t.w (bb j o)).symm
   cases b <;> exact L.trans W.symm
  have K : ∀ (t : Cocone (M ⋙ homBipartiteCat.{u})) {j₁ D : J} (P : M.obj j₁) (N : M.obj D),
   s.ι.app j₁ P = s.ι.app D N →
   eqToHom (g t j₁ false).symm ≫ tM (t.ι.app j₁) (P : (HomBipartite.src : cL (M.obj j₁)) ⟶ .tgt) ≫
    eqToHom (g t j₁ true) =
   eqToHom (g t D false).symm ≫ tM (t.ι.app D) (N : (HomBipartite.src : cL (M.obj D)) ⟶ .tgt) ≫
    eqToHom (g t D true) := fun t {_ _} P N hx => by
   obtain ⟨k, u₁, u₂, A⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 hx
   have y : ∀ {j : J} (x : M.obj j) (u : j ⟶ k), eqToHom (g t j false).symm ≫ tM (t.ι.app j)
      (x : (HomBipartite.src : cL (M.obj j)) ⟶ .tgt) ≫
     eqToHom (g t j true) =
    eqToHom (g t k false).symm ≫ tM (t.ι.app k)
      (M.map u x : (HomBipartite.src : cL (M.obj k)) ⟶ .tgt) ≫
     eqToHom (g t k true) := fun {j} x u => by
    let B : (HomBipartite.src : cL (M.obj j)) ⟶ .tgt := x
    let U : (HomBipartite.src : cL (M.obj k)) ⟶ .tgt := M.map u x
    have hc' : tM (t.ι.app j) B = eqToHom (bq (fun n : homBipartiteCat.obj (M.obj j) ⟶ t.pt =>
      n.toFunctor.obj .src) (t.w u).symm) ≫
     tM (t.ι.app k) U ≫
     eqToHom (bq (fun n : homBipartiteCat.obj (M.obj j) ⟶ t.pt =>
      n.toFunctor.obj .tgt) (t.w u)) :=
     fA (t.w u).symm B
    have h : ∀ {R H G F E Q : t.pt} (a : R ⟶ H) (b : H ⟶ G) (c : G ⟶ F) (d : F ⟶ E) (e : E ⟶ Q),
     a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ (d ≫ e) := by
     intros; simp only [aw]
    exact (bq (fun z => eqToHom (g t j false).symm ≫ z ≫ eqToHom (g t j true))
     hc').trans ((h _ _ _ _ _).trans (bs (fun p q => p ≫ tM (t.ι.app k) U ≫ q) (bl _ _) (bl _ _)))
   rw [y P u₁, y N u₂, A]
  exact
   { desc := fun t =>
      (
       { obj := fun a => match a with
          | .src => (tF (t.ι.app o)).obj (i false)
          | .tgt => (tF (t.ι.app o)).obj (i true)
         map := fun {a b} m => match a, b, m with
          | .src, .src, _ => 𝟙 _
          | .tgt, .tgt, _ => 𝟙 _
          | .tgt, .src, m => bA m
          | .src, .tgt, x =>
           let l := Types.jointly_surjective M hs x
           eqToHom (g t l.choose false).symm ≫ tM (t.ι.app l.choose) (l.choose_spec.choose :
              (HomBipartite.src : cL (M.obj l.choose)) ⟶ .tgt) ≫
            eqToHom (g t l.choose true)
         map_id := fun a => by cases a <;> rfl
         map_comp := fun {a b c} m₁ m₂ => by
          cases a <;> cases b <;> cases c
          · exact (au _).symm
          · exact (au _).symm
          · exact bA m₂
          · exact (av _).symm
          · exact bA m₁
          · exact bA m₁
          · exact bA m₂
          · exact (au _).symm } :
       cL s.pt ⥤ t.pt).toCatHom
     fac := fun t j => bN (ad (fun a => by
       cases a
       · exact (g t j false).symm
       · exact (g t j true).symm)
      (fun a b m => by
       cases a <;> cases b
       · cases m; have L := (tF (t.ι.app j)).map_id (i (Z := M.obj j) false)
         exact ((bm _ _).symm.trans (bl (g t j false).symm
          (g t j false)).symm).trans (bq (eqToHom _ ≫ ·) ((au _).symm.trans (bq (· ≫ _) L.symm)))
       · let l := Types.jointly_surjective M hs (s.ι.app j m)
         exact K t l.choose_spec.choose m l.choose_spec.choose_spec
       · exact bA m
       · cases m; have L := (tF (t.ι.app j)).map_id (i (Z := M.obj j) true)
         exact ((bm _ _).symm.trans (bl (g t j true).symm
          (g t j true)).symm).trans (bq (eqToHom _ ≫ ·) ((au _).symm.trans (bq (· ≫ _) L.symm)))))
     uniq := fun t C r => by
      have A : ∀ b : Bool, C.toFunctor.obj (i b) = tO (t.ι.app o) (i b) := fun b => by
       cases b
       · exact bq (fun n : homBipartiteCat.obj (M.obj o) ⟶ t.pt =>
          n.toFunctor.obj .src) (r o)
       · exact bq (fun n : homBipartiteCat.obj (M.obj o) ⟶ t.pt =>
          n.toFunctor.obj .tgt) (r o)
      refine bN (ad (fun a => by
        cases a
        · exact A false
        · exact A true)
       (fun a b m => by
        cases a <;> cases b
        · cases m
          exact (C.toFunctor.map_id (i (Z := s.pt) false)).trans (((bm _ _).symm.trans (bl (A false)
            (A false).symm).symm).trans (bq (eqToHom _ ≫ ·) (au _).symm))
        · let l := Types.jointly_surjective M hs m
          let B : (HomBipartite.src : cL (M.obj l.choose)) ⟶ .tgt := l.choose_spec.choose
          have T : C.toFunctor.obj (i false) =
           tO (t.ι.app l.choose) (i false) :=
           bq (fun n : homBipartiteCat.obj (M.obj l.choose) ⟶ t.pt =>
            n.toFunctor.obj .src) (r l.choose)
          have S : tO (t.ι.app l.choose) (i true) = C.toFunctor.obj (i true) :=
           bq (fun n : homBipartiteCat.obj (M.obj l.choose) ⟶ t.pt =>
            n.toFunctor.obj .tgt) (r l.choose).symm
          have hc' : C.toFunctor.map (s.ι.app l.choose B : (HomBipartite.src : cL s.pt) ⟶ .tgt) =
           eqToHom T ≫ tM (t.ι.app l.choose) B ≫ eqToHom S :=
           fA (r l.choose) B
          have V : m = (s.ι.app l.choose B : (HomBipartite.src : cL s.pt) ⟶ .tgt) :=
           l.choose_spec.choose_spec.symm
          have h : ∀ {R H G F E Q : t.pt} (a : R ⟶ H) (b : H ⟶ G)
           (c : G ⟶ F) (d : F ⟶ E) (e : E ⟶ Q),
           (a ≫ b) ≫ c ≫ (d ≫ e) = a ≫ (b ≫ c ≫ d) ≫ e := by
           intros; simp only [aw]
          exact (bq C.toFunctor.map V).trans (hc'.trans
           ((bs (fun p q => p ≫ tM (t.ι.app l.choose) B ≫ q)
            (bl (A false) (g t l.choose false).symm).symm
            (bl (g t l.choose true) (A true).symm).symm).trans
            (h _ _ _ _ _)))
        · exact bA m
        · cases m
          exact (C.toFunctor.map_id (i (Z := s.pt) true)).trans (((bm _ _).symm.trans (bl (A true)
            (A true).symm).symm).trans (bq (eqToHom _ ≫ ·) (au _).symm)))) }⟩⟩⟩⟩
private lemma ga {T : Type u} (hT : IsTerminal T) : codiscreteCatFunctor.{u}.IsRightAdjoint ∧
  (ct codiscreteCatFunctor.{u} hT).IsRightAdjoint ∧
  (∀ X : Type u, aq (codiscreteCatFunctor.{u}.obj X)) ∧
  (∀ X : Type u, cm (tF (codiscreteCatFunctor.{u}.map (hT.from X)))) ∧
  ¬ cs (codiscreteCatFunctor.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
  ¬ (∀ j : codiscreteCatFunctor.{u}.obj T, (cp codiscreteCatFunctor.{u} hT j).IsCorepresentable) ∧
  ¬ IsPresheafCategory.{u} (cc codiscreteCatFunctor.{u}) := by
 have l : bD (Unique T) := by
  let G : T := hT.from PUnit.{u + 1} ⟨⟩
  exact ⟨⟨⟨G⟩, fun t =>
   ac (hT.hom_ext (am fun _ : PUnit.{u + 1} => t) (hT.from PUnit.{u + 1})) ⟨⟩⟩⟩
 have _ : Unique T := l.some
 have b : Cat.objects.{u, u} ⊣ codiscreteCatFunctor.{u} := aK
  { homEquiv := fun A X =>
     { toFun := fun f => ({ obj := fun a => ⟨f a⟩, map := fun _ => ⟨⟩ } : A ⥤ cI X).toCatHom
       invFun := fun F => am fun a => (tO F a).val, left_inv := fun _ => rfl
       right_inv := fun F => bN (ad (fun _ => rfl) (fun _ _ _ => rfl)) }
    homEquiv_naturality_left_symm := fun _ _ => rfl, homEquiv_naturality_right := fun _ _ => rfl }
 have o : (ct codiscreteCatFunctor.{u} hT).IsRightAdjoint :=
  ⟨Over.forget _ ⋙ Cat.objects.{u, u}, ⟨aK
   { homEquiv := fun U X =>
      { toFun := fun f => aD (b.homEquiv U.1 X f) (bN (ad (fun _ => bq Codiscrete.mk (bB _ _))
          (fun _ _ _ => rfl)))
        invFun := fun E => (b.homEquiv U.1 X).symm E.1
        left_inv := fun f => (b.homEquiv U.1 X).symm_apply_apply f
        right_inv := fun _ => aC ((b.homEquiv _ _).apply_symm_apply _) }
     homEquiv_naturality_left_symm := fun _ _ => rfl
     homEquiv_naturality_right := fun _ _ => aC rfl }⟩⟩
 have i : ∀ X : Type u, aq (codiscreteCatFunctor.{u}.obj X) :=
  fun X => ⟨fun x _ _ => ⟨x, ⟨⟩, ⟨⟩, rfl, rfl⟩⟩
 have q : ∀ X : Type u,
  cm (tF (codiscreteCatFunctor.{u}.map (hT.from X))) :=
  fun X => ⟨⟨fun _ => rfl⟩, fun a₂ j₁ _ =>
   ⟨⟨a₂, ⟨⟨⟩, ⟨⟩, rfl, rfl⟩, ⟨⟩, rfl⟩, fun _ _ _ _ _ _ _ _ => ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩, rfl, rfl⟩⟩⟩
 have e : ¬ cs (codiscreteCatFunctor.{u}.map (hT.from (ULift.{u} Bool))).toFunctor := fun h => by
  obtain ⟨h₀, _⟩ := (h ⟨ULift.up true⟩ (⟨⟩ :
   (⟨hT.from (ULift.{u} Bool) (ULift.up true)⟩ : cI T) ⟶ _)).2
   ⟨ULift.up false⟩ ⟨ULift.up true⟩
   (bq Codiscrete.mk (bB _ _)) rfl ⟨⟩ ⟨⟩ rfl rfl
  exact Bool.noConfusion (bq (fun z : cI (ULift.{u} Bool) => z.val.down) h₀)
 have d : ¬ (∀ j : codiscreteCatFunctor.{u}.obj T,
  (cp codiscreteCatFunctor.{u} hT j).IsCorepresentable) := fun k => by
  obtain ⟨A, ⟨c⟩⟩ := (k ⟨default⟩).has_corepresentation
  have g : ∀ X : Type u,
   Subsingleton (co codiscreteCatFunctor.{u} hT ⟨default⟩ X) :=
   fun X => ⟨Quot.ind fun p₁ => Quot.ind fun p₂ =>
    bz ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩, rfl⟩⟩
  by_cases hemp : IsEmpty A
  · have w : bD (A ⟶ PEmpty.{u + 1}) := ⟨am fun a => bC (hemp.false a)⟩
    obtain ⟨p, _⟩ := Quot.exists_rep (c.homEquiv w.some); exact bA p.1.val
  · obtain ⟨D⟩ := not_isEmpty_iff.1 hemp; let n : A ⟶ ULift.{u} Bool := am fun _ => ULift.up false
    let m : A ⟶ ULift.{u} Bool := am fun _ => ULift.up true
    have : n = m := c.homEquiv.injective (@bB _ (g _) _ _)
    exact Bool.noConfusion (bq ULift.down (ac this D))
 have y : ¬ IsPresheafCategory.{u} (cc codiscreteCatFunctor.{u}) := fun J => by
   obtain ⟨_, ⟨P⟩⟩ := (presheafGrothendieck_arbitrary_base_iff codiscreteCatFunctor.{u}).1.1 J
   obtain ⟨T', C, _, B⟩ := eF hT (eM i P); obtain ⟨A, ⟨c⟩⟩ := B ⟨C.from T default⟩
   by_cases hemp : IsEmpty A
   · obtain ⟨p, _⟩ := Quot.exists_rep (c.homEquiv (am fun a : A => bC (hemp.false a) :
       A ⟶ PEmpty.{u + 1}))
     exact bA p.1.val
   · obtain ⟨D⟩ := not_isEmpty_iff.1 hemp; let n : A ⟶ ULift.{u} Bool := am fun _ => ULift.up false
     let m : A ⟶ ULift.{u} Bool := am fun _ => ULift.up true
     have H : c.homEquiv n = c.homEquiv m := by
      obtain ⟨p₁, s⟩ := Quot.exists_rep (c.homEquiv n)
      obtain ⟨p₂, r⟩ := Quot.exists_rep (c.homEquiv m); rw [← s, ← r]
      exact bz ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩, rfl⟩
     exact Bool.noConfusion (bq ULift.down (ac (c.homEquiv.injective H) D))
 exact ⟨⟨Cat.objects, ⟨b⟩⟩, o, i, q, e, d, y⟩
private lemma gc {T : Type u} (hT : IsTerminal T) : (ct homBipartiteCat.{u} hT).IsRightAdjoint ∧
  (∀ j : homBipartiteCat.{u}.obj T, (cp homBipartiteCat.{u} hT j).IsCorepresentable) ∧
  PreservesFilteredColimitsOfSize.{u, u} homBipartiteCat.{u} ∧
  (∀ X : Type u, cF 2 (homBipartiteCat.{u}.obj X) ∧ aq (homBipartiteCat.{u}.obj X)) ∧
  ¬ cm (homBipartiteCat.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
  ¬ IsPresheafCategory.{u} (cc homBipartiteCat.{u}) := by
 have m : bD (Unique T) := by
  let x : T := hT.from PUnit.{u + 1} ⟨⟩
  exact ⟨⟨⟨x⟩, fun t =>
   ac (hT.hom_ext (am fun _ : PUnit.{u + 1} => t) (hT.from PUnit.{u + 1})) ⟨⟩⟩⟩
 have _ : Unique T := m.some; have o : (ct homBipartiteCat.{u} hT).IsRightAdjoint := g8 hT
 have c : ∀ j : homBipartiteCat.{u}.obj T,
  (cp homBipartiteCat.{u} hT j).IsCorepresentable := fun j => by
  have i : (cp homBipartiteCat.{u} hT j).CorepresentableBy PEmpty.{u + 1} :=
   { homEquiv := fun {X} =>
      let w : homBipartiteCat.{u}.obj X := match j with | .src => .src | .tgt => .tgt
      have r : tO (homBipartiteCat.{u}.map (hT.from X)) w = j := by cases j <;> rfl
      { toFun := fun _ => Quot.mk _ ⟨w, bp r⟩, invFun := fun _ => am fun e => bA e
        left_inv := fun f => cN.{u} (fun e => bA e)
        right_inv := Quot.ind fun ⟨a, s⟩ => by
         cases j <;> cases a
         · exact bz ⟨bF HomBipartite.src, rfl⟩
         · exact bA (show (HomBipartite.tgt : cL T) ⟶ .src from s.hom)
         · exact bA (show (HomBipartite.tgt : cL T) ⟶ .src from s.inv)
         · exact bz ⟨bF HomBipartite.tgt, rfl⟩ }
     homEquiv_comp := fun _ _ => by
      cases j <;> exact bz ⟨bF _, rfl⟩ }
  exact i.isCorepresentable
 have g := g9.{u}
 have l : ∀ X : Type u, cF 2 (homBipartiteCat.{u}.obj X) := fun X =>
  ⟨fun a => match a with | .src => 0 | .tgt => 1, fun a b f => by
   cases a <;> cases b
   · cases f; exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩
   · exact ⟨Nat.zero_le 1, fun h => absurd (bq Fin.val h) Nat.zero_ne_one⟩
   · exact bA f
   · cases f; exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩⟩
 have k : ∀ X : Type u, aq (homBipartiteCat.{u}.obj X) := fun X =>
  ⟨fun a e _ => by
   cases a <;> cases e <;> exact ⟨_, 𝟙 _, 𝟙 _, rfl, rfl⟩⟩
 have d : ¬ cm (homBipartiteCat.{u}.map (hT.from (ULift.{u} Bool))).toFunctor := fun ⟨hf, _⟩ => by
  let z : (HomBipartite.src : cL (ULift.{u} Bool)) ⟶ .tgt := ULift.up false
  let y : (HomBipartite.src : cL (ULift.{u} Bool)) ⟶ .tgt := ULift.up true
  have q : z = y := hf.map_injective (by apply bB (α := T))
  exact Bool.noConfusion (bq ULift.down q)
 have p : ¬ IsPresheafCategory.{u} (cc homBipartiteCat.{u}) := fun A => by
  obtain ⟨_, ⟨P⟩⟩ := (presheafGrothendieck_arbitrary_base_iff homBipartiteCat.{u}).1.1 A
  let n := eM k P
  exact d (eE (n.equiv (ULift.{u} Bool)) (n.equiv T) (n.mapIso (hT.from (ULift.{u} Bool)))
   (eD n.arity (hT.from (ULift.{u} Bool))))
 exact ⟨o, c, g, fun X => ⟨l X, k X⟩, d, p⟩
private noncomputable def gd {J : Type u} [Category.{u} J] [IsFiltered J]
 {F : J ⥤ Type u} (s : Cocone F)
 (c : ∀ x : s.pt, ∃ (j : J) (y : F.obj j), s.ι.app j y = x)
 (l : ∀ {j : J} (a b : F.obj j),
  s.ι.app j a = s.ι.app j b → ∃ (k : J) (w : j ⟶ k), F.map w a = F.map w b) :
 IsColimit s :=
 have i : ∀ (t : Cocone F) {j₁ g : J} (e : F.obj j₁) (d : F.obj g),
  s.ι.app j₁ e = s.ι.app g d → t.ι.app j₁ e = t.ι.app g d :=
  fun t {j₁ g} e d h => by
   let m := bf j₁ g; let u₁ := ba j₁ g; let u₂ := bb j₁ g
   have n : s.ι.app m (F.map u₁ e) = s.ι.app m (F.map u₂ d) := (ac (s.w u₁) e).trans
     (h.trans (ac (s.w u₂) d).symm)
   obtain ⟨k, w, hw⟩ := l _ _ n
   have q : t.ι.app k (F.map w (F.map u₁ e)) = t.ι.app j₁ e := (ac (t.w w) (F.map u₁ e)).trans
     (ac (t.w u₁) e)
   have p : t.ι.app k (F.map w (F.map u₂ d)) = t.ι.app g d := (ac (t.w w) (F.map u₂ d)).trans
     (ac (t.w u₂) d)
   exact q.symm.trans ((bq (t.ι.app k) hw).trans p)
 { desc := fun t => am fun x =>
    t.ι.app (c x).choose (c x).choose_spec.choose
   fac := fun t j => cN.{u} fun y =>
    i t (c (s.ι.app j y)).choose_spec.choose y (c (s.ι.app j y)).choose_spec.choose_spec
   uniq := fun t m n => cN.{u} fun x =>
    let j := (c x).choose; let y := (c x).choose_spec.choose
    have o : s.ι.app j y = x := (c x).choose_spec.choose_spec
    (bq m o.symm).trans ((ac (n j) y).trans (i t y (c x).choose_spec.choose rfl)) }
private lemma ge : (∀ ⦃X Y : Type u⦄ (f : X ⟶ Y), cs (tF (sym2DiscreteCat.{u}.map f))) ∧
  PreservesFilteredColimitsOfSize.{u, u} sym2DiscreteCat.{u} ∧
  ¬ cA sym2TypeFunctor.{u} ∧
  ¬ IsPresheafCategory.{u} (cc sym2DiscreteCat.{u}) := by
 have _ : PreservesFilteredColimitsOfSize.{u, u} sym2TypeFunctor.{u} :=
  ⟨fun J _ _ => ⟨fun {M} => ⟨fun {s} hs => ⟨gd ((sym2TypeFunctor.{u}).mapCocone s)
    (Quot.ind fun ⟨y, x⟩ => by
     obtain ⟨j₁, t, rfl⟩ := Types.jointly_surjective M hs y
     obtain ⟨i, r, rfl⟩ := Types.jointly_surjective M hs x; let k := bf j₁ i
     refine ⟨k, Quot.mk (bL _) (M.map (ba j₁ i) t, M.map (bb j₁ i) r), ?_⟩
     have o := ac (s.w (ba j₁ i)) t; have n := ac (s.w (bb j₁ i)) r
     exact bq (Quot.mk (bL s.pt)) (bv o n))
    (fun {j} => Quot.ind fun ⟨a₁, a₂⟩ => Quot.ind fun ⟨b₁, b₂⟩ h => by
     have l := Sym2.eq_iff.1 h; rcases l with ⟨o, n⟩ | ⟨o, n⟩
     · obtain ⟨A, u₁, v₁, hu₁⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 o
       obtain ⟨z, u₂, v₂, hu₂⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 n
       let c₁ := bg u₁ v₁; let g : j ⟶ c₁ := u₁ ≫ bc u₁ v₁
       have hw₁ : M.map g a₁ = M.map g b₁ := by
        have c := bd u₁ v₁
        calc M.map (u₁ ≫ bc u₁ v₁) a₁ = M.map (bc u₁ v₁) (M.map u₁ a₁) := by rw [M.map_comp]; rfl
         _ = M.map (bc u₁ v₁) (M.map v₁ b₁) := by rw [hu₁]
         _ = M.map (v₁ ≫ bc u₁ v₁) b₁ := by rw [M.map_comp]; rfl
         _ = M.map g b₁ := by rw [← c]
       let c₂ := bg u₂ v₂; let e : j ⟶ c₂ := u₂ ≫ bc u₂ v₂
       have hw₂ : M.map e a₂ = M.map e b₂ := by
        have c := bd u₂ v₂
        calc M.map (u₂ ≫ bc u₂ v₂) a₂ = M.map (bc u₂ v₂) (M.map u₂ a₂) := by rw [M.map_comp]; rfl
         _ = M.map (bc u₂ v₂) (M.map v₂ b₂) := by rw [hu₂]
         _ = M.map (v₂ ≫ bc u₂ v₂) b₂ := by rw [M.map_comp]; rfl
         _ = M.map e b₂ := by rw [← c]
       let m := bf c₁ c₂; let p₁ := g ≫ ba c₁ c₂; let p₂ := e ≫ bb c₁ c₂; let q := bg p₁ p₂
       let w : j ⟶ q := p₁ ≫ bc p₁ p₂; refine ⟨q, w, Sym2.eq_iff.2 (Or.inl ⟨?_, ?_⟩)⟩
       · dsimp [w, p₁]; rw [aw, M.map_comp, bh, hw₁, ← bh, ← M.map_comp]
       · have c : w = p₂ ≫ bc p₁ p₂ := bd p₁ p₂; rw [c]; dsimp [p₂]
         rw [aw, M.map_comp, bh, hw₂, ← bh, ← M.map_comp]
     · obtain ⟨A, u₁, v₁, hu₁⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 o
       obtain ⟨z, u₂, v₂, hu₂⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 n
       let c₁ := bg u₁ v₁; let g : j ⟶ c₁ := u₁ ≫ bc u₁ v₁
       have hw₁ : M.map g a₁ = M.map g b₂ := by
        have c := bd u₁ v₁
        calc M.map (u₁ ≫ bc u₁ v₁) a₁ = M.map (bc u₁ v₁) (M.map u₁ a₁) := by rw [M.map_comp]; rfl
         _ = M.map (bc u₁ v₁) (M.map v₁ b₂) := by rw [hu₁]
         _ = M.map (v₁ ≫ bc u₁ v₁) b₂ := by rw [M.map_comp]; rfl
         _ = M.map g b₂ := by rw [← c]
       let c₂ := bg u₂ v₂; let e : j ⟶ c₂ := u₂ ≫ bc u₂ v₂
       have hw₂ : M.map e a₂ = M.map e b₁ := by
        have c := bd u₂ v₂
        calc M.map (u₂ ≫ bc u₂ v₂) a₂ = M.map (bc u₂ v₂) (M.map u₂ a₂) := by rw [M.map_comp]; rfl
         _ = M.map (bc u₂ v₂) (M.map v₂ b₁) := by rw [hu₂]
         _ = M.map (v₂ ≫ bc u₂ v₂) b₁ := by rw [M.map_comp]; rfl
         _ = M.map e b₁ := by rw [← c]
       let m := bf c₁ c₂; let p₁ := g ≫ ba c₁ c₂; let p₂ := e ≫ bb c₁ c₂; let q := bg p₁ p₂
       let w : j ⟶ q := p₁ ≫ bc p₁ p₂; refine ⟨q, w, Sym2.eq_iff.2 (Or.inr ⟨?_, ?_⟩)⟩
       · dsimp [w, p₁]; rw [aw, M.map_comp, bh, hw₁, ← bh, ← M.map_comp]
       · have c : w = p₂ ≫ bc p₁ p₂ := bd p₁ p₂; rw [c]; dsimp [p₂]
         rw [aw, M.map_comp, bh, hw₂, ← bh, ← M.map_comp])⟩⟩⟩⟩
 have d : ¬ cA sym2TypeFunctor.{u} := g5 sym2TypeFunctor.{u}
   ⟨⟨⟨Quot.mk (bL PUnit.{u + 1}) (⟨⟩, ⟨⟩)⟩, Quot.ind fun ⟨⟨⟩, ⟨⟩⟩ => rfl⟩⟩
   ⟨
    { toFun := Quot.lift (fun p : ULift.{u} Bool × ULift.{u} Bool =>
        match p.1.down, p.2.down with
        | false, false => (0 : Fin 3)
        | false, true => 1
        | true, false => 1
        | true, true => 2)
       (fun p q h => by
        cases h
        · rfl
        · rename_i a b; rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl)
      invFun := fun k =>
       if k.val = 0 then Quot.mk (bL (ULift.{u} Bool)) (ULift.up false, ULift.up false)
       else if k.val = 1 then Quot.mk (bL (ULift.{u} Bool)) (ULift.up false, ULift.up true)
       else Quot.mk (bL (ULift.{u} Bool)) (ULift.up true, ULift.up true)
      left_inv := Quot.ind fun ⟨⟨b₁⟩, ⟨b₂⟩⟩ => by
       cases b₁ <;> cases b₂
       · rfl
       · rfl
       · exact Sym2.eq_swap
       · rfl
      right_inv := fun ⟨v, hv⟩ => by
       rcases v with _ | _ | _ | v
       · rfl
       · rfl
       · rfl
       · omega }⟩
 have _ : PreservesColimitsOfSize.{u, u} discreteCatFunctor.{u} := fG.leftAdjoint_preservesColimits
 exact ⟨fun _ _ f => fS (sym2TypeFunctor.map f),
  comp_preservesFilteredColimits sym2TypeFunctor.{u} discreteCatFunctor.{u},
  d, fun B => d ((g7 _).1 B)⟩
private lemma gg : (∀ ⦃X Y : Type u⦄ (f : X ⟶ Y), cs (tF (finsetDiscreteCat.{u}.map f))) ∧
  PreservesFilteredColimitsOfSize.{u, u} finsetDiscreteCat.{u} ∧
  ¬ cA finsetTypeFunctor.{u} ∧
  ¬ IsPresheafCategory.{u} (cc finsetDiscreteCat.{u}) := by
 have _ : PreservesFilteredColimitsOfSize.{u, u} finsetTypeFunctor.{u} :=
  ⟨fun J _ _ => ⟨fun {M} => ⟨fun {s} hs => ⟨gd ((finsetTypeFunctor.{u}).mapCocone s)
    (fun S : Finset s.pt => by
     let _ : bK s.pt := bi s.pt; let _ : bJ { x : s.pt // x ∈ S } := bI _
     have a1 : ∀ x : { x : s.pt // x ∈ S }, ∃ (j : J) (y : M.obj j), s.ι.app j y = x.1 :=
      fun x => Types.jointly_surjective M hs x.1
     choose a0 y hy using a1; obtain ⟨N, C⟩ := fI a0
     let _ : bK (M.obj N) := bi (M.obj N)
     let S0 : Finset (M.obj N) := S.attach.image fun x => M.map (C x).some (y x)
     refine ⟨N, S0, ?_⟩; change @bH _ _ (bi s.pt) (s.ι.app N) S0 = S; apply Finset.ext; intro z
     simp only [S0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
     refine ⟨?_, fun W => ⟨_, ⟨z, W, rfl⟩, (ac (s.w (C ⟨z, W⟩).some) (y ⟨z, W⟩)).trans (hy ⟨z, W⟩)⟩⟩
     rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
     have h0 : s.ι.app N (M.map (C ⟨w, hw⟩).some (y ⟨w, hw⟩)) = w :=
      (ac (s.w (C ⟨w, hw⟩).some) (y ⟨w, hw⟩)).trans (hy ⟨w, hw⟩)
     rwa [h0])
    (fun {j} (E D : Finset (M.obj j)) h12 => by
     let _ : bK s.pt := bi s.pt; let _ : bK (M.obj j) := bi (M.obj j)
     change @bH _ _ (bi s.pt) (s.ι.app j) E = @bH _ _ (bi s.pt) (s.ι.app j) D at h12
     have K : ∀ a : { x // x ∈ E }, ∃ (b : D) (k : J) (w : j ⟶ k),
      M.map w a.1 = M.map w b.1 := fun a => by
      have o : s.ι.app j a.1 ∈ @bH _ _ (bi s.pt) (s.ι.app j) D := by
       rw [← h12]; exact Finset.mem_image_of_mem _ a.2
      obtain ⟨b, hb, b1⟩ := Finset.mem_image.1 o
      obtain ⟨k, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 b1.symm
      let c := bg u v; refine ⟨⟨b, hb⟩, c, u ≫ bc u v, ?_⟩; have hq := bd u v
      calc M.map (u ≫ bc u v) a.1 = M.map (bc u v) (M.map u a.1) := by rw [M.map_comp]; rfl
       _ = M.map (bc u v) (M.map v b) := by rw [huv]
       _ = M.map (v ≫ bc u v) b := by rw [M.map_comp]; rfl
       _ = _ := by rw [← hq]
     have H : ∀ b : { x // x ∈ D }, ∃ (a : E) (k : J) (w : j ⟶ k),
      M.map w b.1 = M.map w a.1 := fun b => by
      have o : s.ι.app j b.1 ∈ @bH _ _ (bi s.pt) (s.ι.app j) E := by
       rw [h12]; exact Finset.mem_image_of_mem _ b.2
      obtain ⟨a, r, a3⟩ := Finset.mem_image.1 o
      obtain ⟨k, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff M hs).1 a3.symm
      let c := bg u v; refine ⟨⟨a, r⟩, c, u ≫ bc u v, ?_⟩; have hq := bd u v
      calc M.map (u ≫ bc u v) b.1 = M.map (bc u v) (M.map u b.1) := by rw [M.map_comp]; rfl
       _ = M.map (bc u v) (M.map v a) := by rw [huv]
       _ = M.map (v ≫ bc u v) a := by rw [M.map_comp]; rfl
       _ = _ := by rw [← hq]
     let Idx : Type u := { x // x ∈ E } ⊕ { x // x ∈ D }
     let _ : bJ Idx := @bI Idx ⟨E.attach.disjSum D.attach, fun z => Finset.mem_disjSum.2
      (match z with
       | .inl x => .inl ⟨x, E.mem_attach x, rfl⟩
       | .inr x => .inr ⟨x, D.mem_attach x, rfl⟩)⟩
     choose T k1 w1 hw₁ using K
     choose U k2 w2 hw₂ using H; obtain ⟨k0, B⟩ := fI (bP k1 k2 : Idx → J)
     let q : Idx → (j ⟶ k0) := fun z =>
      match z with
      | Sum.inl a => w1 a ≫ (B (Sum.inl a)).some
      | Sum.inr b => w2 b ≫ (B (Sum.inr b)).some
     by_cases hne : bD Idx
     · obtain ⟨L, uE, P⟩ := fJ q (fun _ => q hne.some); let F : j ⟶ L := q hne.some ≫ uE
       refine ⟨L, F, ?_⟩; let _ : bK (M.obj L) := bi (M.obj L)
       change @bH _ _ (bi (M.obj L)) (M.map F) E = @bH _ _ (bi (M.obj L)) (M.map F) D
       apply Finset.ext; intro z; simp only [Finset.mem_image]; constructor
       · rintro ⟨a, r, rfl⟩; refine ⟨(T ⟨a, r⟩).1, (T ⟨a, r⟩).2, ?_⟩
         have he : F = w1 ⟨a, r⟩ ≫ (B (Sum.inl ⟨a, r⟩)).some ≫ uE := by
          simpa [F, q, aw] using (P (Sum.inl ⟨a, r⟩)).symm
         rw [he, M.map_comp]; exact bq (M.map _) (hw₁ ⟨a, r⟩).symm
       · rintro ⟨b, hb, rfl⟩; refine ⟨(U ⟨b, hb⟩).1, (U ⟨b, hb⟩).2, ?_⟩
         have he : F = w2 ⟨b, hb⟩ ≫ (B (Sum.inr ⟨b, hb⟩)).some ≫ uE := by
          simpa [F, q, aw] using (P (Sum.inr ⟨b, hb⟩)).symm
         rw [he, M.map_comp]; exact bq (M.map _) (hw₂ ⟨b, hb⟩).symm
     · have c0 : E = ∅ := Finset.eq_empty_of_forall_notMem fun a r =>
        hne ⟨Sum.inl ⟨a, r⟩⟩
       have b2 : D = ∅ := Finset.eq_empty_of_forall_notMem fun b hb =>
        hne ⟨Sum.inr ⟨b, hb⟩⟩
       subst c0 b2
       exact ⟨j, 𝟙 j, rfl⟩)⟩⟩⟩⟩
 have n : ¬ cA finsetTypeFunctor.{u} := by
  rintro ⟨I, A, ⟨d⟩⟩
  let m : Type u ⥤ Type u :=
   { obj := fun X => { S : Finset X // S.Nonempty }
     map := fun {X Y} f => am fun S =>
      ⟨@bH X Y (bi Y) f S.1, @Finset.Nonempty.image X Y (bi Y) S.1 S.2 f⟩
     map_id := fun X => cN.{u} (fun _ => bt (by let _ := bi X; exact Finset.image_id'))
     map_comp := fun {X Y Z} f g => cN.{u} (fun S => bt
      (by let _ := bi Y; let _ := bi Z; exact (S.1.image_image (g := g) (f := f)).symm)) }
  have t : cA m := by
   let fT : ∀ i : I, A i ⟶ PUnit.{u + 1} := fun _ => am fun _ => ⟨⟩
   let I1 : Type u := { i : I // (d.hom.app PUnit.{u + 1} ⟨i, fT i⟩).Nonempty }
   have e : ∀ {X : Type u} (i : I) (f : A i ⟶ X),
    (d.hom.app X ⟨i, f⟩).Nonempty ↔ (d.hom.app PUnit.{u + 1} ⟨i, fT i⟩).Nonempty :=
    fun {X} i f => by
     let l : X ⟶ PUnit.{u + 1} := am fun _ => ⟨⟩
     have hn := ac (d.hom.naturality l) ⟨i, f⟩; have a2 : f ≫ l = fT i := rfl
     change d.hom.app PUnit.{u + 1} ⟨i, f ≫ l⟩ =
      @bH X PUnit.{u + 1} (bi _) l (d.hom.app X ⟨i, f⟩) at hn
     rw [a2] at hn; rw [hn]; let _ := bi PUnit.{u + 1}
     exact Finset.image_nonempty.symm
   exact ⟨I1, fun j => A j.1, ⟨al (fun X => aJ
     { toFun := fun ⟨j, f⟩ => ⟨d.hom.app X ⟨j.1, f⟩, (e j.1 f).2 j.2⟩
       invFun := fun ⟨S, R⟩ =>
        let p := d.inv.app X S
        ⟨⟨p.1, (e p.1 p.2).1 (by
         have h0 : d.hom.app X ⟨p.1, p.2⟩ = S := ac (d.inv_hom_id_app X) S
         rw [h0]; exact R)⟩, p.2⟩
       left_inv := fun ⟨⟨i, hi⟩, f⟩ => by
        have h := ac (d.hom_inv_id_app X) ⟨i, f⟩; dsimp at h ⊢
        have h1 : (d.inv.app X (d.hom.app X ⟨i, f⟩)).1 = i := bq Sigma.fst h; refine bu (bt h1) ?_
        exact (Sigma.ext_iff.1 h).2
       right_inv := fun ⟨S, _⟩ => bt (ac (d.inv_hom_id_app X) S) })
    (fun g => cN.{u} (fun ⟨j, f⟩ => bt (show d.hom.app _ ⟨j.1, f ≫ g⟩ = _ from
      ac (d.hom.naturality g) ⟨j.1, f⟩)))⟩⟩
  refine g5 m ⟨⟨⟨⟨{PUnit.unit}, Finset.singleton_nonempty _⟩⟩, fun ⟨S, ⟨⟨⟩, R⟩⟩ => bt
    (Finset.ext fun ⟨⟩ => ⟨fun _ => Finset.mem_singleton_self _, fun _ => R⟩)⟩⟩
   ⟨?_⟩ t
  let _ : bK (ULift.{u} Bool) := bi _; let V : Finset (ULift.{u} Bool) := {ULift.up false}
  let s1 : Finset (ULift.{u} Bool) := {ULift.up true}
  let s2 : Finset (ULift.{u} Bool) := {ULift.up false, ULift.up true}
  exact
   { toFun := fun ⟨S, _⟩ =>
      if ULift.up false ∈ S then if ULift.up true ∈ S then 2 else 0
      else 1
     invFun := fun k =>
      if k.val = 0 then ⟨V, Finset.singleton_nonempty _⟩
      else if k.val = 1 then ⟨s1, Finset.singleton_nonempty _⟩
      else ⟨s2, ⟨ULift.up false, Finset.mem_insert_self _ _⟩⟩
     left_inv := fun ⟨S, R⟩ => bt (by
      by_cases hf : ULift.up false ∈ S <;> by_cases G : ULift.up true ∈ S
      · simp only [hf, G, if_true]; change s2 = S
        apply Finset.ext; rintro ⟨_ | _⟩ <;> simp [s2, hf, G]
      · simp only [hf, G, if_true, if_false]; change V = S
        apply Finset.ext; rintro ⟨_ | _⟩ <;> simp [V, hf, G]
      · simp only [hf, G, if_true, if_false]; change s1 = S
        apply Finset.ext; rintro ⟨_ | _⟩ <;> simp [s1, hf, G]
      · obtain ⟨⟨_ | _⟩, hm⟩ := R
        · exact bC (hf hm)
        · exact bC (G hm))
     right_inv := fun ⟨v, hv⟩ => by
      have Q : (ULift.up false : ULift.{u} Bool) ≠ ULift.up true :=
       fun h => Bool.noConfusion (bq ULift.down h)
      rcases v with _ | _ | _ | v
      · simp [V, Q.symm]
      · simp [s1, Q]
      · simp [s2]
      · omega }
 have _ : PreservesColimitsOfSize.{u, u} discreteCatFunctor.{u} := fG.leftAdjoint_preservesColimits
 exact ⟨fun _ _ f => fS (finsetTypeFunctor.map f),
  comp_preservesFilteredColimits finsetTypeFunctor.{u} discreteCatFunctor.{u},
  n, fun hP => n ((g7 _).1 hP)⟩
private lemma gh : cu z2ActionGroupoidCat.{u} ∧ (∀ X : Type u, aq (z2ActionGroupoidCat.{u}.obj X)) ∧
  (∀ X : Type u, bD (Quot (fun p q : cM X => bD (p ≅ q)) ≃ Sym2 X)) ∧
  IsPresheafCategory.{u} (cc z2ActionGroupoidCat.{u}) := by
 let π : fZ.{u} ⥤ Type u :=
  { obj := fun _ => ULift.{u} Bool, map := fun b => am fun x => ULift.up (xor b.down x.down)
    map_id := fun _ => cN.{u} (fun ⟨x⟩ => br ULift.up (Bool.false_xor x))
    map_comp := fun a b => cN.{u} (fun ⟨x⟩ => br ULift.up (by
     rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> cases x <;> rfl)) }
 obtain ⟨c⟩ : bD (cg π ≅ z2ActionGroupoidCat.{u}) := ⟨al (fun X =>
   { hom := (
       { obj := fun a => ⟨(a.hom (ULift.up false), a.hom (ULift.up true))⟩
         map := fun {a₁ a₂} m => ULift.up ⟨m.1.down, by
          have o := ac (aa m) (ULift.up false : ULift.{u} Bool)
          have n := ac (aa m) (ULift.up true : ULift.{u} Bool); rcases d : m.1 with ⟨_ | _⟩
          · rw [d] at o n; exact bv o.symm n.symm
          · rw [d] at o n; exact bv n.symm o.symm⟩
         map_id := fun _ => rfl, map_comp := fun _ _ => rfl } :
       a4 π X ⥤ cM X).toCatHom
     inv := (
       { obj := fun p => a5 (Y := (⟨⟨⟩⟩ : fZ.{u})) (am (fun b : ULift.{u} Bool =>
           if b.down then p.pair.2 else p.pair.1) :
           π.obj (⟨⟨⟩⟩ : fZ.{u}) ⟶ X)
         map := fun {p₁ p₂} m => a6 (ULift.up m.down.1 : (⟨⟨⟩⟩ : fZ.{u}) ⟶ ⟨⟨⟩⟩)
          (cN.{u} (fun ⟨b⟩ => by
           rcases m with ⟨⟨_ | _, d⟩⟩ <;> cases b
           · exact (bq Prod.fst d).symm
           · exact (bq Prod.snd d).symm
           · exact (bq Prod.snd d).symm
           · exact (bq Prod.fst d).symm))
         map_id := fun _ => rfl, map_comp := fun _ _ => rfl } :
       cM X ⥤ a4 π X).toCatHom
     hom_inv_id := bN (ad (fun a => by
       rcases a with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩
       have hf : (am fun b : ULift.{u} Bool =>
        if b.down then f (ULift.up true) else f (ULift.up false)) = f :=
        cN.{u} (fun ⟨b⟩ => by cases b <;> rfl)
       exact bq (fun g : π.obj (⟨⟨⟩⟩ : fZ.{u}) ⟶ X =>
        a5 g) hf)
      (fun a₁ a₂ m => by
       have l : ∀ (B A z w : a4 π X) (D : B = z) (C : A = w) (u : B ⟶ A) (v : z ⟶ w),
        eqToHom (bq aF D.symm) ≫ u.1 ≫ eqToHom (bq aF C) = v.1 →
        u = eqToHom D ≫ v ≫ eqToHom C.symm := by
        rintro _ _ _ _ rfl rfl u v h; rw [bm, bm, au, av] at h ⊢; exact a9 _ _ h
       refine l _ _ a₁ a₂ ?_ ?_ _ m (by rw [bm, bm, au, av]; rfl)
       rcases a₂ with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, _⟩
       exact bq (fun g : π.obj (⟨⟨⟩⟩ : fZ.{u}) ⟶ X =>
        a5 g) (cN.{u} fun ⟨b⟩ => by cases b <;> rfl)))
     inv_hom_id := bN (ad (fun ⟨⟨_, _⟩⟩ => rfl) (fun _ _ m => br ULift.up (bt
       ((Bool.xor_false m.down.1).symm.trans (Bool.false_xor _).symm)))) })
  (fun _ => bN (ad (fun _ => rfl) (fun _ _ m => br ULift.up (bt
    ((Bool.xor_false m.1.down).symm.trans (Bool.false_xor _).symm)))))⟩
 have k : ∀ X : Type u, aq (z2ActionGroupoidCat.{u}.obj X) := fun _ => ⟨fun p e F => by
   have t : xor e.down.1 e.down.1 = e.down.1 := bq (fun m => m.down.1) F; rcases e with ⟨⟨_ | _, _⟩⟩
   · exact ⟨p, 𝟙 p, 𝟙 p, rfl, rfl⟩
   · cases t⟩
 have G : IsPresheafCategory.{u} (cc z2ActionGroupoidCat.{u}) := by
  let r := fD π c
  let E (X : Type u) : z2ActionGroupoidCat.{u}.obj X ≌ (z2ActionGroupoidCat.{u} ⋙ ch).obj X :=
   have _ := k X; eH
  refine (presheafGrothendieck_arbitrary_base_iff z2ActionGroupoidCat.{u}).1.2 ⟨g6, ⟨
    { Idx := fZ.{u}, arity := π, equiv := fun X => (r.equiv X).trans (E X)
      mapIso := fun {_ _} f =>
       Functor.isoWhiskerRight (r.mapIso f) (toKaroubi _)
      mapIso_id := fun X a =>
       have i : ∀ {x y : z2ActionGroupoidCat.{u}.obj X} (h : x = y)
        (hK : (toKaroubi _).obj x = (toKaroubi _).obj y),
        eqToHom h = (eqToHom hK).f := by rintro _ _ rfl _; rfl
       (bq (fun m => (toKaroubi _).map m) (r.mapIso_id X a)).trans
        (Karoubi.hom_ext _ _ (bq (· ≫ _) (i _ _)))
      mapIso_comp := fun {_ _ Z} f g a =>
       have i : ∀ {x y : z2ActionGroupoidCat.{u}.obj Z} (h : x = y)
        (hK : (toKaroubi _).obj x = (toKaroubi _).obj y),
        eqToHom h = (eqToHom hK).f := by rintro _ _ rfl _; rfl
       (bq (fun m => (toKaroubi _).map m) (r.mapIso_comp f g a)).trans
        (Karoubi.hom_ext _ _ (bq (· ≫ _) (i _ _))) }⟩⟩
 have j : ∀ X : Type u, bD (Quot (fun p q : cM X => bD (p ≅ q)) ≃ Sym2 X) := fun X =>
  ⟨
   { toFun := Quot.lift (fun p => Quot.mk (bL X) p.pair) fun p _ ⟨s⟩ => by
      rcases s.hom with ⟨⟨_ | _, h⟩⟩
      · exact bq (Quot.mk (bL X)) h
      · exact (Sym2.eq_swap (a := p.pair.1) (b := p.pair.2)).trans (bq (Quot.mk (bL X)) h)
     invFun := Sym2.lift ⟨fun a b => Quot.mk _ (Z2SquareGroupoid.mk (a, b)), fun _ _ =>
      bz ⟨
       { hom := ULift.up ⟨true, rfl⟩, inv := ULift.up ⟨true, rfl⟩, hom_inv_id := rfl
         inv_hom_id := rfl }⟩⟩
     left_inv := Quot.ind fun ⟨⟨_, _⟩⟩ => rfl
     right_inv := Sym2.ind fun _ _ => rfl }⟩
 exact ⟨⟨fZ.{u}, bj, π, ⟨c⟩⟩, k, j, G⟩

/-- Sharp independence of all hypotheses of Theorem 3. -/
theorem sharp_independence_counterexamples {T : Type u} (hT : IsTerminal T) :
    (codiscreteCatFunctor.{u}.IsRightAdjoint ∧
      (terminalSliceFunctor codiscreteCatFunctor.{u} hT).IsRightAdjoint ∧
      (∀ X : Type u, IsIdempotentComplete (codiscreteCatFunctor.{u}.obj X)) ∧
      (∀ X : Type u,
        IsStreetDiscreteFibration (codiscreteCatFunctor.{u}.map (hT.from X)).toFunctor) ∧
      ¬ IsStrictDiscreteFibration
        (codiscreteCatFunctor.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
      ¬ (∀ j : codiscreteCatFunctor.{u}.obj T,
        (essentialFiberFunctor codiscreteCatFunctor.{u} hT j).IsCorepresentable) ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck codiscreteCatFunctor.{u})) ∧
    ((terminalSliceFunctor homBipartiteCat.{u} hT).IsRightAdjoint ∧
      (∀ j : homBipartiteCat.{u}.obj T,
        (essentialFiberFunctor homBipartiteCat.{u} hT j).IsCorepresentable) ∧
      PreservesFilteredColimitsOfSize.{u, u} homBipartiteCat.{u} ∧
      (∀ X : Type u, IsDirectOfHeight 2 (homBipartiteCat.{u}.obj X) ∧
        IsIdempotentComplete (homBipartiteCat.{u}.obj X)) ∧
      ¬ IsStreetDiscreteFibration
        (homBipartiteCat.{u}.map (hT.from (ULift.{u} Bool))).toFunctor ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck homBipartiteCat.{u})) ∧
    ((∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
        IsStrictDiscreteFibration (sym2DiscreteCat.{u}.map f).toFunctor) ∧
      PreservesFilteredColimitsOfSize.{u, u} sym2DiscreteCat.{u} ∧
      ¬ IsFamiliallyRepresentable sym2TypeFunctor.{u} ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck sym2DiscreteCat.{u})) ∧
    ((∀ ⦃X Y : Type u⦄ (f : X ⟶ Y),
        IsStrictDiscreteFibration (finsetDiscreteCat.{u}.map f).toFunctor) ∧
      PreservesFilteredColimitsOfSize.{u, u} finsetDiscreteCat.{u} ∧
      ¬ IsFamiliallyRepresentable finsetTypeFunctor.{u} ∧
      ¬ IsPresheafCategory.{u} (PresheafGrothendieck finsetDiscreteCat.{u})) ∧
    (IsStrictlyDisplayedFamilial z2ActionGroupoidCat.{u} ∧
      (∀ X : Type u, IsIdempotentComplete (z2ActionGroupoidCat.{u}.obj X)) ∧
      (∀ X : Type u,
        Nonempty (Quot (fun p q : Z2SquareGroupoid X ↦ Nonempty (p ≅ q)) ≃ Sym2 X)) ∧
      IsPresheafCategory.{u} (PresheafGrothendieck z2ActionGroupoidCat.{u})) :=
 ⟨ga hT, gc hT, ge, gg, gh⟩
end Mathoverflow414012

end
