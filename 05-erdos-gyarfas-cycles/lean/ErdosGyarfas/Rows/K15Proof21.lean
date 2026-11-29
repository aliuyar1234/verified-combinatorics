import ErdosGyarfas.Rows.K15Data21
import ErdosGyarfas.Rows.K15Proof20

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f4341 : RowForcing.Closed 15 s4341 :=
  checked [⟨s4340,f4340⟩] seg4341 valid4341

theorem f4342 : RowForcing.Closed 15 s4342 :=
  checked [⟨s4341,f4341⟩] seg4342 valid4342

theorem f4343 : RowForcing.Closed 15 s4343 :=
  checked [⟨s4339,f4339⟩,⟨s4342,f4342⟩] seg4343 valid4343

theorem f4344 : RowForcing.Closed 15 s4344 :=
  checked [⟨s4334,f4334⟩,⟨s4339,f4339⟩,⟨s4343,f4343⟩] seg4344 valid4344

theorem f4345 : RowForcing.Closed 15 s4345 :=
  checked [⟨s4334,f4334⟩,⟨s4344,f4344⟩] seg4345 valid4345

theorem f4346 : RowForcing.Closed 15 s4346 :=
  checked [⟨s4329,f4329⟩,⟨s4345,f4345⟩] seg4346 valid4346

theorem f4347 : RowForcing.Closed 15 s4347 :=
  checked [⟨s4346,f4346⟩] seg4347 valid4347

theorem f4348 : RowForcing.Closed 15 s4348 :=
  checked [⟨s4347,f4347⟩] seg4348 valid4348

theorem f4349 : RowForcing.Closed 15 s4349 :=
  checked [⟨s4348,f4348⟩] seg4349 valid4349

theorem f4350 : RowForcing.Closed 15 s4350 :=
  checked [⟨s4347,f4347⟩] seg4350 valid4350

theorem f4351 : RowForcing.Closed 15 s4351 :=
  checked [⟨s4349,f4349⟩,⟨s4350,f4350⟩] seg4351 valid4351

theorem f4352 : RowForcing.Closed 15 s4352 :=
  checked [⟨s4351,f4351⟩] seg4352 valid4352

theorem f4353 : RowForcing.Closed 15 s4353 :=
  checked [⟨s4352,f4352⟩] seg4353 valid4353

theorem f4354 : RowForcing.Closed 15 s4354 :=
  checked [⟨s4353,f4353⟩] seg4354 valid4354

theorem f4355 : RowForcing.Closed 15 s4355 :=
  checked [⟨s4354,f4354⟩] seg4355 valid4355

theorem f4356 : RowForcing.Closed 15 s4356 :=
  checked [] seg4356 valid4356

theorem f4357 : RowForcing.Closed 15 s4357 :=
  checked [⟨s4356,f4356⟩] seg4357 valid4357

theorem f4358 : RowForcing.Closed 15 s4358 :=
  checked [] seg4358 valid4358

theorem f4359 : RowForcing.Closed 15 s4359 :=
  checked [⟨s4357,f4357⟩,⟨s4358,f4358⟩] seg4359 valid4359

theorem f4360 : RowForcing.Closed 15 s4360 :=
  checked [⟨s4359,f4359⟩] seg4360 valid4360

theorem f4361 : RowForcing.Closed 15 s4361 :=
  checked [⟨s4360,f4360⟩] seg4361 valid4361

theorem f4362 : RowForcing.Closed 15 s4362 :=
  checked [] seg4362 valid4362

theorem f4363 : RowForcing.Closed 15 s4363 :=
  checked [⟨s4362,f4362⟩] seg4363 valid4363

theorem f4364 : RowForcing.Closed 15 s4364 :=
  checked [⟨s4363,f4363⟩] seg4364 valid4364

theorem f4365 : RowForcing.Closed 15 s4365 :=
  checked [⟨s4364,f4364⟩] seg4365 valid4365

theorem f4366 : RowForcing.Closed 15 s4366 :=
  checked [] seg4366 valid4366

theorem f4367 : RowForcing.Closed 15 s4367 :=
  checked [⟨s4366,f4366⟩] seg4367 valid4367

theorem f4368 : RowForcing.Closed 15 s4368 :=
  checked [] seg4368 valid4368

theorem f4369 : RowForcing.Closed 15 s4369 :=
  checked [⟨s4368,f4368⟩] seg4369 valid4369

theorem f4370 : RowForcing.Closed 15 s4370 :=
  checked [⟨s4369,f4369⟩] seg4370 valid4370

theorem f4371 : RowForcing.Closed 15 s4371 :=
  checked [⟨s4370,f4370⟩] seg4371 valid4371

theorem f4372 : RowForcing.Closed 15 s4372 :=
  checked [] seg4372 valid4372

theorem f4373 : RowForcing.Closed 15 s4373 :=
  checked [] seg4373 valid4373

theorem f4374 : RowForcing.Closed 15 s4374 :=
  checked [⟨s4373,f4373⟩,⟨s4372,f4372⟩] seg4374 valid4374

theorem f4375 : RowForcing.Closed 15 s4375 :=
  checked [⟨s4371,f4371⟩,⟨s4372,f4372⟩,⟨s4374,f4374⟩] seg4375 valid4375

theorem f4376 : RowForcing.Closed 15 s4376 :=
  checked [⟨s4371,f4371⟩,⟨s4375,f4375⟩] seg4376 valid4376

theorem f4377 : RowForcing.Closed 15 s4377 :=
  checked [⟨s4361,f4361⟩,⟨s4365,f4365⟩,⟨s4367,f4367⟩,⟨s4376,f4376⟩] seg4377 valid4377

theorem f4378 : RowForcing.Closed 15 s4378 :=
  checked [⟨s4347,f4347⟩,⟨s4355,f4355⟩,⟨s4377,f4377⟩] seg4378 valid4378

theorem f4379 : RowForcing.Closed 15 s4379 :=
  checked [] seg4379 valid4379

theorem f4380 : RowForcing.Closed 15 s4380 :=
  checked [] seg4380 valid4380

theorem f4381 : RowForcing.Closed 15 s4381 :=
  checked [⟨s4380,f4380⟩] seg4381 valid4381

theorem f4382 : RowForcing.Closed 15 s4382 :=
  checked [⟨s4381,f4381⟩] seg4382 valid4382

theorem f4383 : RowForcing.Closed 15 s4383 :=
  checked [] seg4383 valid4383

theorem f4384 : RowForcing.Closed 15 s4384 :=
  checked [⟨s4383,f4383⟩] seg4384 valid4384

theorem f4385 : RowForcing.Closed 15 s4385 :=
  checked [⟨s4384,f4384⟩] seg4385 valid4385

theorem f4386 : RowForcing.Closed 15 s4386 :=
  checked [⟨s4385,f4385⟩] seg4386 valid4386

theorem f4387 : RowForcing.Closed 15 s4387 :=
  checked [] seg4387 valid4387

theorem f4388 : RowForcing.Closed 15 s4388 :=
  checked [] seg4388 valid4388

theorem f4389 : RowForcing.Closed 15 s4389 :=
  checked [⟨s4388,f4388⟩] seg4389 valid4389

theorem f4390 : RowForcing.Closed 15 s4390 :=
  checked [] seg4390 valid4390

theorem f4391 : RowForcing.Closed 15 s4391 :=
  checked [] seg4391 valid4391

theorem f4392 : RowForcing.Closed 15 s4392 :=
  checked [⟨s4391,f4391⟩] seg4392 valid4392

theorem f4393 : RowForcing.Closed 15 s4393 :=
  checked [⟨s4389,f4389⟩,⟨s4390,f4390⟩,⟨s4392,f4392⟩] seg4393 valid4393

theorem f4394 : RowForcing.Closed 15 s4394 :=
  checked [⟨s4378,f4378⟩,⟨s4382,f4382⟩,⟨s4387,f4387⟩,⟨s4393,f4393⟩] seg4394 valid4394

theorem f4395 : RowForcing.Closed 15 s4395 :=
  checked [⟨s4382,f4382⟩,⟨s4386,f4386⟩,⟨s4394,f4394⟩] seg4395 valid4395

theorem f4396 : RowForcing.Closed 15 s4396 :=
  checked [] seg4396 valid4396

theorem f4397 : RowForcing.Closed 15 s4397 :=
  checked [] seg4397 valid4397

theorem f4398 : RowForcing.Closed 15 s4398 :=
  checked [] seg4398 valid4398

theorem f4399 : RowForcing.Closed 15 s4399 :=
  checked [⟨s4398,f4398⟩] seg4399 valid4399

theorem f4400 : RowForcing.Closed 15 s4400 :=
  checked [⟨s4399,f4399⟩] seg4400 valid4400

theorem f4401 : RowForcing.Closed 15 s4401 :=
  checked [⟨s4400,f4400⟩] seg4401 valid4401

theorem f4402 : RowForcing.Closed 15 s4402 :=
  checked [⟨s4401,f4401⟩] seg4402 valid4402

theorem f4403 : RowForcing.Closed 15 s4403 :=
  checked [⟨s4402,f4402⟩] seg4403 valid4403

theorem f4404 : RowForcing.Closed 15 s4404 :=
  checked [⟨s4403,f4403⟩] seg4404 valid4404

theorem f4405 : RowForcing.Closed 15 s4405 :=
  checked [⟨s4404,f4404⟩] seg4405 valid4405

theorem f4406 : RowForcing.Closed 15 s4406 :=
  checked [⟨s4405,f4405⟩] seg4406 valid4406

theorem f4407 : RowForcing.Closed 15 s4407 :=
  checked [⟨s4406,f4406⟩] seg4407 valid4407

theorem f4408 : RowForcing.Closed 15 s4408 :=
  checked [⟨s4407,f4407⟩] seg4408 valid4408

theorem f4409 : RowForcing.Closed 15 s4409 :=
  checked [⟨s4396,f4396⟩,⟨s3687,f3687⟩,⟨s4408,f4408⟩] seg4409 valid4409

theorem f4410 : RowForcing.Closed 15 s4410 :=
  checked [] seg4410 valid4410

theorem f4411 : RowForcing.Closed 15 s4411 :=
  checked [] seg4411 valid4411

theorem f4412 : RowForcing.Closed 15 s4412 :=
  checked [⟨s4411,f4411⟩] seg4412 valid4412

theorem f4413 : RowForcing.Closed 15 s4413 :=
  checked [⟨s4409,f4409⟩,⟨s4412,f4412⟩] seg4413 valid4413

theorem f4414 : RowForcing.Closed 15 s4414 :=
  checked [⟨s4379,f4379⟩,⟨s4396,f4396⟩,⟨s4397,f4397⟩,⟨s4409,f4409⟩,⟨s4410,f4410⟩,⟨s4412,f4412⟩,⟨s3687,f3687⟩,⟨s4413,f4413⟩] seg4414 valid4414

theorem f4415 : RowForcing.Closed 15 s4415 :=
  checked [⟨s4327,f4327⟩,⟨s4378,f4378⟩,⟨s4379,f4379⟩,⟨s4395,f4395⟩,⟨s4396,f4396⟩,⟨s4414,f4414⟩] seg4415 valid4415

theorem f4416 : RowForcing.Closed 15 s4416 :=
  checked [] seg4416 valid4416

theorem f4417 : RowForcing.Closed 15 s4417 :=
  checked [⟨s4416,f4416⟩] seg4417 valid4417

theorem f4418 : RowForcing.Closed 15 s4418 :=
  checked [⟨s4417,f4417⟩] seg4418 valid4418

theorem f4419 : RowForcing.Closed 15 s4419 :=
  checked [] seg4419 valid4419

theorem f4420 : RowForcing.Closed 15 s4420 :=
  checked [⟨s4419,f4419⟩] seg4420 valid4420

theorem f4421 : RowForcing.Closed 15 s4421 :=
  checked [⟨s4420,f4420⟩] seg4421 valid4421

theorem f4422 : RowForcing.Closed 15 s4422 :=
  checked [⟨s4421,f4421⟩] seg4422 valid4422

theorem f4423 : RowForcing.Closed 15 s4423 :=
  checked [] seg4423 valid4423

theorem f4424 : RowForcing.Closed 15 s4424 :=
  checked [⟨s4423,f4423⟩] seg4424 valid4424

theorem f4425 : RowForcing.Closed 15 s4425 :=
  checked [⟨s4424,f4424⟩] seg4425 valid4425

theorem f4426 : RowForcing.Closed 15 s4426 :=
  checked [] seg4426 valid4426

theorem f4427 : RowForcing.Closed 15 s4427 :=
  checked [] seg4427 valid4427

theorem f4428 : RowForcing.Closed 15 s4428 :=
  checked [⟨s4427,f4427⟩] seg4428 valid4428

theorem f4429 : RowForcing.Closed 15 s4429 :=
  checked [⟨s4428,f4428⟩] seg4429 valid4429

theorem f4430 : RowForcing.Closed 15 s4430 :=
  checked [⟨s4429,f4429⟩] seg4430 valid4430

theorem f4431 : RowForcing.Closed 15 s4431 :=
  checked [⟨s4430,f4430⟩] seg4431 valid4431

theorem f4432 : RowForcing.Closed 15 s4432 :=
  checked [] seg4432 valid4432

theorem f4433 : RowForcing.Closed 15 s4433 :=
  checked [] seg4433 valid4433

theorem f4434 : RowForcing.Closed 15 s4434 :=
  checked [⟨s4433,f4433⟩] seg4434 valid4434

theorem f4435 : RowForcing.Closed 15 s4435 :=
  checked [⟨s4431,f4431⟩,⟨s4434,f4434⟩] seg4435 valid4435

theorem f4436 : RowForcing.Closed 15 s4436 :=
  checked [⟨s4435,f4435⟩] seg4436 valid4436

theorem f4437 : RowForcing.Closed 15 s4437 :=
  checked [⟨s4432,f4432⟩,⟨s4436,f4436⟩] seg4437 valid4437

theorem f4438 : RowForcing.Closed 15 s4438 :=
  checked [⟨s4431,f4431⟩,⟨s4437,f4437⟩] seg4438 valid4438

theorem f4439 : RowForcing.Closed 15 s4439 :=
  checked [] seg4439 valid4439

theorem f4440 : RowForcing.Closed 15 s4440 :=
  checked [⟨s4439,f4439⟩] seg4440 valid4440

theorem f4441 : RowForcing.Closed 15 s4441 :=
  checked [⟨s4440,f4440⟩] seg4441 valid4441

theorem f4442 : RowForcing.Closed 15 s4442 :=
  checked [⟨s4441,f4441⟩] seg4442 valid4442

theorem f4443 : RowForcing.Closed 15 s4443 :=
  checked [] seg4443 valid4443

theorem f4444 : RowForcing.Closed 15 s4444 :=
  checked [⟨s4443,f4443⟩] seg4444 valid4444

theorem f4445 : RowForcing.Closed 15 s4445 :=
  checked [⟨s4444,f4444⟩] seg4445 valid4445

theorem f4446 : RowForcing.Closed 15 s4446 :=
  checked [⟨s4445,f4445⟩] seg4446 valid4446

theorem f4447 : RowForcing.Closed 15 s4447 :=
  checked [⟨s4446,f4446⟩] seg4447 valid4447

theorem f4448 : RowForcing.Closed 15 s4448 :=
  checked [⟨s4447,f4447⟩] seg4448 valid4448

theorem f4449 : RowForcing.Closed 15 s4449 :=
  checked [⟨s4448,f4448⟩] seg4449 valid4449

theorem f4450 : RowForcing.Closed 15 s4450 :=
  checked [⟨s4449,f4449⟩] seg4450 valid4450

theorem f4451 : RowForcing.Closed 15 s4451 :=
  checked [⟨s4450,f4450⟩] seg4451 valid4451

theorem f4452 : RowForcing.Closed 15 s4452 :=
  checked [⟨s4415,f4415⟩] seg4452 valid4452

theorem f4453 : RowForcing.Closed 15 s4453 :=
  checked [⟨s4452,f4452⟩] seg4453 valid4453

theorem f4454 : RowForcing.Closed 15 s4454 :=
  checked [⟨s4453,f4453⟩] seg4454 valid4454

theorem f4455 : RowForcing.Closed 15 s4455 :=
  checked [⟨s4422,f4422⟩] seg4455 valid4455

theorem f4456 : RowForcing.Closed 15 s4456 :=
  checked [⟨s4455,f4455⟩] seg4456 valid4456

theorem f4457 : RowForcing.Closed 15 s4457 :=
  checked [⟨s4455,f4455⟩,⟨s4456,f4456⟩] seg4457 valid4457

theorem f4458 : RowForcing.Closed 15 s4458 :=
  checked [⟨s4454,f4454⟩,⟨s4457,f4457⟩] seg4458 valid4458

theorem f4459 : RowForcing.Closed 15 s4459 :=
  checked [⟨s4451,f4451⟩,⟨s4458,f4458⟩] seg4459 valid4459

theorem f4460 : RowForcing.Closed 15 s4460 :=
  checked [] seg4460 valid4460

theorem f4461 : RowForcing.Closed 15 s4461 :=
  checked [⟨s3877,f3877⟩,⟨s4460,f4460⟩] seg4461 valid4461

theorem f4462 : RowForcing.Closed 15 s4462 :=
  checked [] seg4462 valid4462

theorem f4463 : RowForcing.Closed 15 s4463 :=
  checked [⟨s4462,f4462⟩] seg4463 valid4463

theorem f4464 : RowForcing.Closed 15 s4464 :=
  checked [⟨s4463,f4463⟩] seg4464 valid4464

theorem f4465 : RowForcing.Closed 15 s4465 :=
  checked [] seg4465 valid4465

theorem f4466 : RowForcing.Closed 15 s4466 :=
  checked [⟨s4464,f4464⟩,⟨s4465,f4465⟩] seg4466 valid4466

theorem f4467 : RowForcing.Closed 15 s4467 :=
  checked [⟨s4466,f4466⟩] seg4467 valid4467

theorem f4468 : RowForcing.Closed 15 s4468 :=
  checked [⟨s4467,f4467⟩] seg4468 valid4468

theorem f4469 : RowForcing.Closed 15 s4469 :=
  checked [] seg4469 valid4469

theorem f4470 : RowForcing.Closed 15 s4470 :=
  checked [⟨s4469,f4469⟩] seg4470 valid4470

theorem f4471 : RowForcing.Closed 15 s4471 :=
  checked [⟨s4468,f4468⟩,⟨s4470,f4470⟩,⟨s4461,f4461⟩] seg4471 valid4471

theorem f4472 : RowForcing.Closed 15 s4472 :=
  checked [] seg4472 valid4472

theorem f4473 : RowForcing.Closed 15 s4473 :=
  checked [⟨s4472,f4472⟩] seg4473 valid4473

theorem f4474 : RowForcing.Closed 15 s4474 :=
  checked [⟨s4473,f4473⟩] seg4474 valid4474

theorem f4475 : RowForcing.Closed 15 s4475 :=
  checked [] seg4475 valid4475

theorem f4476 : RowForcing.Closed 15 s4476 :=
  checked [] seg4476 valid4476

theorem f4477 : RowForcing.Closed 15 s4477 :=
  checked [⟨s4474,f4474⟩,⟨s4475,f4475⟩,⟨s4476,f4476⟩] seg4477 valid4477

theorem f4478 : RowForcing.Closed 15 s4478 :=
  checked [⟨s4474,f4474⟩,⟨s4477,f4477⟩] seg4478 valid4478

theorem f4479 : RowForcing.Closed 15 s4479 :=
  checked [] seg4479 valid4479

theorem f4480 : RowForcing.Closed 15 s4480 :=
  checked [⟨s4479,f4479⟩] seg4480 valid4480

theorem f4481 : RowForcing.Closed 15 s4481 :=
  checked [⟨s4480,f4480⟩] seg4481 valid4481

theorem f4482 : RowForcing.Closed 15 s4482 :=
  checked [⟨s4481,f4481⟩] seg4482 valid4482

theorem f4483 : RowForcing.Closed 15 s4483 :=
  checked [⟨s4422,f4422⟩] seg4483 valid4483

theorem f4484 : RowForcing.Closed 15 s4484 :=
  checked [⟨s4483,f4483⟩] seg4484 valid4484

theorem f4485 : RowForcing.Closed 15 s4485 :=
  checked [⟨s4483,f4483⟩,⟨s4484,f4484⟩] seg4485 valid4485

theorem f4486 : RowForcing.Closed 15 s4486 :=
  checked [⟨s4482,f4482⟩,⟨s4485,f4485⟩] seg4486 valid4486

theorem f4487 : RowForcing.Closed 15 s4487 :=
  checked [] seg4487 valid4487

theorem f4488 : RowForcing.Closed 15 s4488 :=
  checked [⟨s4487,f4487⟩] seg4488 valid4488

theorem f4489 : RowForcing.Closed 15 s4489 :=
  checked [] seg4489 valid4489

theorem f4490 : RowForcing.Closed 15 s4490 :=
  checked [] seg4490 valid4490

theorem f4491 : RowForcing.Closed 15 s4491 :=
  checked [⟨s4490,f4490⟩] seg4491 valid4491

theorem f4492 : RowForcing.Closed 15 s4492 :=
  checked [⟨s4491,f4491⟩] seg4492 valid4492

theorem f4493 : RowForcing.Closed 15 s4493 :=
  checked [] seg4493 valid4493

theorem f4494 : RowForcing.Closed 15 s4494 :=
  checked [⟨s4493,f4493⟩] seg4494 valid4494

theorem f4495 : RowForcing.Closed 15 s4495 :=
  checked [⟨s4492,f4492⟩,⟨s4489,f4489⟩,⟨s4494,f4494⟩] seg4495 valid4495

theorem f4496 : RowForcing.Closed 15 s4496 :=
  checked [⟨s4489,f4489⟩,⟨s4495,f4495⟩] seg4496 valid4496

theorem f4497 : RowForcing.Closed 15 s4497 :=
  checked [⟨s4488,f4488⟩,⟨s4496,f4496⟩] seg4497 valid4497

theorem f4498 : RowForcing.Closed 15 s4498 :=
  checked [⟨s4497,f4497⟩] seg4498 valid4498

theorem f4499 : RowForcing.Closed 15 s4499 :=
  checked [] seg4499 valid4499

theorem f4500 : RowForcing.Closed 15 s4500 :=
  checked [⟨s4498,f4498⟩,⟨s4499,f4499⟩] seg4500 valid4500

theorem f4501 : RowForcing.Closed 15 s4501 :=
  checked [] seg4501 valid4501

theorem f4502 : RowForcing.Closed 15 s4502 :=
  checked [⟨s4501,f4501⟩] seg4502 valid4502

theorem f4503 : RowForcing.Closed 15 s4503 :=
  checked [⟨s4502,f4502⟩] seg4503 valid4503

theorem f4504 : RowForcing.Closed 15 s4504 :=
  checked [] seg4504 valid4504

theorem f4505 : RowForcing.Closed 15 s4505 :=
  checked [⟨s4471,f4471⟩,⟨s4504,f4504⟩] seg4505 valid4505

theorem f4506 : RowForcing.Closed 15 s4506 :=
  checked [⟨s4505,f4505⟩] seg4506 valid4506

theorem f4507 : RowForcing.Closed 15 s4507 :=
  checked [⟨s4503,f4503⟩] seg4507 valid4507

theorem f4508 : RowForcing.Closed 15 s4508 :=
  checked [⟨s3990,f3990⟩] seg4508 valid4508

theorem f4509 : RowForcing.Closed 15 s4509 :=
  checked [⟨s4508,f4508⟩] seg4509 valid4509

theorem f4510 : RowForcing.Closed 15 s4510 :=
  checked [⟨s4500,f4500⟩,⟨s4503,f4503⟩,⟨s4506,f4506⟩,⟨s4507,f4507⟩,⟨s4509,f4509⟩,⟨s1208,f1208⟩,⟨s4461,f4461⟩] seg4510 valid4510

theorem f4511 : RowForcing.Closed 15 s4511 :=
  checked [⟨s1208,f1208⟩,⟨s4461,f4461⟩,⟨s4471,f4471⟩,⟨s4478,f4478⟩,⟨s4486,f4486⟩,⟨s4510,f4510⟩] seg4511 valid4511

theorem f4512 : RowForcing.Closed 15 s4512 :=
  checked [⟨s4426,f4426⟩,⟨s4438,f4438⟩,⟨s4442,f4442⟩,⟨s4459,f4459⟩,⟨s4511,f4511⟩] seg4512 valid4512

theorem f4513 : RowForcing.Closed 15 s4513 :=
  checked [⟨s4418,f4418⟩,⟨s4422,f4422⟩,⟨s4425,f4425⟩,⟨s4512,f4512⟩] seg4513 valid4513

theorem f4514 : RowForcing.Closed 15 s4514 :=
  checked [] seg4514 valid4514

theorem f4515 : RowForcing.Closed 15 s4515 :=
  checked [] seg4515 valid4515

theorem f4516 : RowForcing.Closed 15 s4516 :=
  checked [] seg4516 valid4516

theorem f4517 : RowForcing.Closed 15 s4517 :=
  checked [] seg4517 valid4517

theorem f4518 : RowForcing.Closed 15 s4518 :=
  checked [⟨s4514,f4514⟩,⟨s4515,f4515⟩,⟨s4516,f4516⟩,⟨s4517,f4517⟩] seg4518 valid4518

theorem f4519 : RowForcing.Closed 15 s4519 :=
  checked [⟨s4518,f4518⟩] seg4519 valid4519

theorem f4520 : RowForcing.Closed 15 s4520 :=
  checked [⟨s4519,f4519⟩] seg4520 valid4520

theorem f4521 : RowForcing.Closed 15 s4521 :=
  checked [] seg4521 valid4521

theorem f4522 : RowForcing.Closed 15 s4522 :=
  checked [⟨s4521,f4521⟩,⟨s3907,f3907⟩] seg4522 valid4522

theorem f4523 : RowForcing.Closed 15 s4523 :=
  checked [⟨s4522,f4522⟩] seg4523 valid4523

theorem f4524 : RowForcing.Closed 15 s4524 :=
  checked [⟨s4523,f4523⟩] seg4524 valid4524

theorem f4525 : RowForcing.Closed 15 s4525 :=
  checked [⟨s4524,f4524⟩] seg4525 valid4525

theorem f4526 : RowForcing.Closed 15 s4526 :=
  checked [] seg4526 valid4526

theorem f4527 : RowForcing.Closed 15 s4527 :=
  checked [⟨s4526,f4526⟩] seg4527 valid4527

theorem f4528 : RowForcing.Closed 15 s4528 :=
  checked [] seg4528 valid4528

theorem f4529 : RowForcing.Closed 15 s4529 :=
  checked [⟨s4528,f4528⟩] seg4529 valid4529

theorem f4530 : RowForcing.Closed 15 s4530 :=
  checked [⟨s4529,f4529⟩] seg4530 valid4530

theorem f4531 : RowForcing.Closed 15 s4531 :=
  checked [⟨s4530,f4530⟩] seg4531 valid4531

theorem f4532 : RowForcing.Closed 15 s4532 :=
  checked [⟨s4531,f4531⟩] seg4532 valid4532

theorem f4533 : RowForcing.Closed 15 s4533 :=
  checked [] seg4533 valid4533

theorem f4534 : RowForcing.Closed 15 s4534 :=
  checked [] seg4534 valid4534

theorem f4535 : RowForcing.Closed 15 s4535 :=
  checked [⟨s4533,f4533⟩,⟨s3861,f3861⟩,⟨s4534,f4534⟩] seg4535 valid4535

theorem f4536 : RowForcing.Closed 15 s4536 :=
  checked [⟨s4532,f4532⟩,⟨s4535,f4535⟩] seg4536 valid4536

theorem f4537 : RowForcing.Closed 15 s4537 :=
  checked [⟨s4527,f4527⟩,⟨s4536,f4536⟩] seg4537 valid4537

theorem f4538 : RowForcing.Closed 15 s4538 :=
  checked [⟨s4525,f4525⟩,⟨s4537,f4537⟩] seg4538 valid4538

theorem f4539 : RowForcing.Closed 15 s4539 :=
  checked [] seg4539 valid4539

theorem f4540 : RowForcing.Closed 15 s4540 :=
  checked [⟨s4539,f4539⟩] seg4540 valid4540

theorem f4541 : RowForcing.Closed 15 s4541 :=
  checked [⟨s4540,f4540⟩] seg4541 valid4541

theorem f4542 : RowForcing.Closed 15 s4542 :=
  checked [⟨s4541,f4541⟩] seg4542 valid4542

theorem f4543 : RowForcing.Closed 15 s4543 :=
  checked [] seg4543 valid4543

theorem f4544 : RowForcing.Closed 15 s4544 :=
  checked [⟨s4543,f4543⟩,⟨s4311,f4311⟩] seg4544 valid4544

theorem f4545 : RowForcing.Closed 15 s4545 :=
  checked [⟨s4544,f4544⟩] seg4545 valid4545

theorem f4546 : RowForcing.Closed 15 s4546 :=
  checked [] seg4546 valid4546

theorem f4547 : RowForcing.Closed 15 s4547 :=
  checked [] seg4547 valid4547

theorem f4548 : RowForcing.Closed 15 s4548 :=
  checked [] seg4548 valid4548

theorem f4549 : RowForcing.Closed 15 s4549 :=
  checked [] seg4549 valid4549

theorem f4550 : RowForcing.Closed 15 s4550 :=
  checked [] seg4550 valid4550

theorem f4551 : RowForcing.Closed 15 s4551 :=
  checked [⟨s4549,f4549⟩,⟨s4546,f4546⟩,⟨s4550,f4550⟩] seg4551 valid4551

theorem f4552 : RowForcing.Closed 15 s4552 :=
  checked [⟨s4538,f4538⟩,⟨s4548,f4548⟩,⟨s4551,f4551⟩] seg4552 valid4552

theorem f4553 : RowForcing.Closed 15 s4553 :=
  checked [⟨s4552,f4552⟩] seg4553 valid4553

theorem f4554 : RowForcing.Closed 15 s4554 :=
  checked [⟨s4553,f4553⟩] seg4554 valid4554

theorem f4555 : RowForcing.Closed 15 s4555 :=
  checked [] seg4555 valid4555

theorem f4556 : RowForcing.Closed 15 s4556 :=
  checked [] seg4556 valid4556

theorem f4557 : RowForcing.Closed 15 s4557 :=
  checked [] seg4557 valid4557

theorem f4558 : RowForcing.Closed 15 s4558 :=
  checked [⟨s4556,f4556⟩,⟨s4546,f4546⟩,⟨s4557,f4557⟩] seg4558 valid4558

theorem f4559 : RowForcing.Closed 15 s4559 :=
  checked [⟨s4538,f4538⟩,⟨s4555,f4555⟩,⟨s4558,f4558⟩] seg4559 valid4559

theorem f4560 : RowForcing.Closed 15 s4560 :=
  checked [] seg4560 valid4560

theorem f4561 : RowForcing.Closed 15 s4561 :=
  checked [] seg4561 valid4561

theorem f4562 : RowForcing.Closed 15 s4562 :=
  checked [⟨s4561,f4561⟩,⟨s4546,f4546⟩] seg4562 valid4562

theorem f4563 : RowForcing.Closed 15 s4563 :=
  checked [⟨s4560,f4560⟩,⟨s4562,f4562⟩] seg4563 valid4563

theorem f4564 : RowForcing.Closed 15 s4564 :=
  checked [⟨s4560,f4560⟩,⟨s4563,f4563⟩] seg4564 valid4564

theorem f4565 : RowForcing.Closed 15 s4565 :=
  checked [⟨s3923,f3923⟩] seg4565 valid4565

theorem f4566 : RowForcing.Closed 15 s4566 :=
  checked [] seg4566 valid4566

theorem f4567 : RowForcing.Closed 15 s4567 :=
  checked [⟨s4566,f4566⟩,⟨s4546,f4546⟩] seg4567 valid4567

theorem f4568 : RowForcing.Closed 15 s4568 :=
  checked [⟨s4564,f4564⟩,⟨s874,f874⟩,⟨s3949,f3949⟩,⟨s4565,f4565⟩,⟨s4567,f4567⟩] seg4568 valid4568

theorem f4569 : RowForcing.Closed 15 s4569 :=
  checked [⟨s4554,f4554⟩,⟨s4559,f4559⟩,⟨s4568,f4568⟩] seg4569 valid4569

theorem f4570 : RowForcing.Closed 15 s4570 :=
  checked [⟨s3861,f3861⟩,⟨s4554,f4554⟩,⟨s4569,f4569⟩] seg4570 valid4570

theorem f4571 : RowForcing.Closed 15 s4571 :=
  checked [⟨s4545,f4545⟩,⟨s4547,f4547⟩,⟨s4570,f4570⟩] seg4571 valid4571

theorem f4572 : RowForcing.Closed 15 s4572 :=
  checked [⟨s4546,f4546⟩,⟨s4571,f4571⟩] seg4572 valid4572

theorem f4573 : RowForcing.Closed 15 s4573 :=
  checked [⟨s3949,f3949⟩,⟨s4545,f4545⟩,⟨s4572,f4572⟩] seg4573 valid4573

theorem f4574 : RowForcing.Closed 15 s4574 :=
  checked [] seg4574 valid4574

theorem f4575 : RowForcing.Closed 15 s4575 :=
  checked [⟨s4574,f4574⟩] seg4575 valid4575

theorem f4576 : RowForcing.Closed 15 s4576 :=
  checked [] seg4576 valid4576

theorem f4577 : RowForcing.Closed 15 s4577 :=
  checked [] seg4577 valid4577

theorem f4578 : RowForcing.Closed 15 s4578 :=
  checked [] seg4578 valid4578

theorem f4579 : RowForcing.Closed 15 s4579 :=
  checked [⟨s4578,f4578⟩] seg4579 valid4579

theorem f4580 : RowForcing.Closed 15 s4580 :=
  checked [⟨s4577,f4577⟩,⟨s4579,f4579⟩] seg4580 valid4580

theorem f4581 : RowForcing.Closed 15 s4581 :=
  checked [⟨s4575,f4575⟩,⟨s4576,f4576⟩,⟨s4580,f4580⟩] seg4581 valid4581

theorem f4582 : RowForcing.Closed 15 s4582 :=
  checked [] seg4582 valid4582

theorem f4583 : RowForcing.Closed 15 s4583 :=
  checked [] seg4583 valid4583

theorem f4584 : RowForcing.Closed 15 s4584 :=
  checked [⟨s4582,f4582⟩,⟨s4583,f4583⟩] seg4584 valid4584

theorem f4585 : RowForcing.Closed 15 s4585 :=
  checked [⟨s4584,f4584⟩] seg4585 valid4585

theorem f4586 : RowForcing.Closed 15 s4586 :=
  checked [] seg4586 valid4586

theorem f4587 : RowForcing.Closed 15 s4587 :=
  checked [⟨s4586,f4586⟩] seg4587 valid4587

theorem f4588 : RowForcing.Closed 15 s4588 :=
  checked [] seg4588 valid4588

theorem f4589 : RowForcing.Closed 15 s4589 :=
  checked [⟨s4587,f4587⟩,⟨s4588,f4588⟩] seg4589 valid4589

theorem f4590 : RowForcing.Closed 15 s4590 :=
  checked [⟨s4589,f4589⟩] seg4590 valid4590

theorem f4591 : RowForcing.Closed 15 s4591 :=
  checked [] seg4591 valid4591

theorem f4592 : RowForcing.Closed 15 s4592 :=
  checked [] seg4592 valid4592

theorem f4593 : RowForcing.Closed 15 s4593 :=
  checked [⟨s4592,f4592⟩] seg4593 valid4593

theorem f4594 : RowForcing.Closed 15 s4594 :=
  checked [⟨s4591,f4591⟩,⟨s4593,f4593⟩] seg4594 valid4594

theorem f4595 : RowForcing.Closed 15 s4595 :=
  checked [] seg4595 valid4595

theorem f4596 : RowForcing.Closed 15 s4596 :=
  checked [⟨s4595,f4595⟩] seg4596 valid4596

theorem f4597 : RowForcing.Closed 15 s4597 :=
  checked [⟨s4596,f4596⟩] seg4597 valid4597

theorem f4598 : RowForcing.Closed 15 s4598 :=
  checked [⟨s4597,f4597⟩] seg4598 valid4598

theorem f4599 : RowForcing.Closed 15 s4599 :=
  checked [⟨s4598,f4598⟩] seg4599 valid4599

theorem f4600 : RowForcing.Closed 15 s4600 :=
  checked [] seg4600 valid4600

theorem f4601 : RowForcing.Closed 15 s4601 :=
  checked [] seg4601 valid4601

theorem f4602 : RowForcing.Closed 15 s4602 :=
  checked [] seg4602 valid4602

theorem f4603 : RowForcing.Closed 15 s4603 :=
  checked [] seg4603 valid4603

theorem f4604 : RowForcing.Closed 15 s4604 :=
  checked [⟨s3948,f3948⟩,⟨s4603,f4603⟩] seg4604 valid4604

theorem f4605 : RowForcing.Closed 15 s4605 :=
  checked [] seg4605 valid4605

theorem f4606 : RowForcing.Closed 15 s4606 :=
  checked [⟨s4601,f4601⟩,⟨s4602,f4602⟩,⟨s4604,f4604⟩,⟨s4605,f4605⟩] seg4606 valid4606

theorem f4607 : RowForcing.Closed 15 s4607 :=
  checked [⟨s4594,f4594⟩,⟨s4599,f4599⟩,⟨s4600,f4600⟩,⟨s4606,f4606⟩] seg4607 valid4607

theorem f4608 : RowForcing.Closed 15 s4608 :=
  checked [⟨s4585,f4585⟩,⟨s4590,f4590⟩,⟨s4607,f4607⟩] seg4608 valid4608

theorem f4609 : RowForcing.Closed 15 s4609 :=
  checked [] seg4609 valid4609

theorem f4610 : RowForcing.Closed 15 s4610 :=
  checked [⟨s4609,f4609⟩] seg4610 valid4610

theorem f4611 : RowForcing.Closed 15 s4611 :=
  checked [] seg4611 valid4611

theorem f4612 : RowForcing.Closed 15 s4612 :=
  checked [⟨s4611,f4611⟩] seg4612 valid4612

theorem f4613 : RowForcing.Closed 15 s4613 :=
  checked [] seg4613 valid4613

theorem f4614 : RowForcing.Closed 15 s4614 :=
  checked [⟨s4612,f4612⟩,⟨s4613,f4613⟩] seg4614 valid4614

theorem f4615 : RowForcing.Closed 15 s4615 :=
  checked [⟨s4610,f4610⟩,⟨s4614,f4614⟩] seg4615 valid4615

theorem f4616 : RowForcing.Closed 15 s4616 :=
  checked [] seg4616 valid4616

theorem f4617 : RowForcing.Closed 15 s4617 :=
  checked [⟨s4616,f4616⟩] seg4617 valid4617

theorem f4618 : RowForcing.Closed 15 s4618 :=
  checked [] seg4618 valid4618

theorem f4619 : RowForcing.Closed 15 s4619 :=
  checked [⟨s4618,f4618⟩] seg4619 valid4619

theorem f4620 : RowForcing.Closed 15 s4620 :=
  checked [⟨s4617,f4617⟩,⟨s4619,f4619⟩] seg4620 valid4620

theorem f4621 : RowForcing.Closed 15 s4621 :=
  checked [⟨s4209,f4209⟩,⟨s4620,f4620⟩] seg4621 valid4621

theorem f4622 : RowForcing.Closed 15 s4622 :=
  checked [] seg4622 valid4622

theorem f4623 : RowForcing.Closed 15 s4623 :=
  checked [] seg4623 valid4623

theorem f4624 : RowForcing.Closed 15 s4624 :=
  checked [] seg4624 valid4624

theorem f4625 : RowForcing.Closed 15 s4625 :=
  checked [⟨s4520,f4520⟩,⟨s4623,f4623⟩,⟨s4624,f4624⟩] seg4625 valid4625

end ErdosGyarfas.Rows.K15
